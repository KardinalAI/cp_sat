use std::panic::{self, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};

use cp_sat::builder::CpModelBuilder;
use cp_sat::ffi;
use cp_sat::proto::{
    constraint_proto::Constraint as CstEnum, ConstraintProto, CpModelProto, CpSolverResponse,
    CpSolverStatus, IntegerVariableProto, IntervalConstraintProto, LinearExpressionProto,
    NoOverlapConstraintProto, SatParameters,
};

/// Verifies that zero-length/default protobuf payloads and empty slices cross the
/// FFI boundary without triggering null-pointer slice UB.
#[test]
fn empty_and_default_protos_roundtrip_safely() {
    let empty_model = CpModelProto::default();
    assert!(ffi::validate_cp_model(&empty_model).is_empty());
    assert!(!ffi::cp_model_stats(&empty_model).is_empty());
    assert!(ffi::solution_is_feasible(&empty_model, &[]));

    let resp = ffi::solve(&empty_model);
    assert_eq!(resp.status(), CpSolverStatus::Optimal);
    assert!(!ffi::cp_solver_response_stats(&resp, false).is_empty());
    assert!(!ffi::cp_solver_response_stats(&CpSolverResponse::default(), true).is_empty());

    let default_params = SatParameters::default();
    let resp_with_params = ffi::solve_with_parameters(&empty_model, &default_params);
    assert_eq!(resp_with_params.status(), CpSolverStatus::Optimal);
}

/// Verifies that returning `false` from a solution observer halts enumeration
/// stickily and never invokes the observer closure again.
#[test]
fn observer_stops_stickily_after_returning_false() {
    let mut model = CpModelBuilder::default();
    let vars: Vec<_> = (0..5).map(|_| model.new_bool_var()).collect();
    model.add_or(vars);

    let params = SatParameters {
        enumerate_all_solutions: Some(true),
        ..Default::default()
    };

    let mut seen = 0usize;
    let response = model.solve_with_observer(
        |_sol| {
            seen += 1;
            seen < 3
        },
        Some(&params),
    );

    assert_eq!(
        seen, 3,
        "observer must not be called again after returning false"
    );
    assert!(matches!(
        response.status(),
        CpSolverStatus::Feasible | CpSolverStatus::Optimal
    ));
}

/// Exercises observer synchronization across multiple concurrent OR-Tools search
/// worker threads (`num_search_workers = 4`).
#[test]
fn observer_works_safely_across_multiple_search_workers() {
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 40)]);
    let y = model.new_int_var([(0, 40)]);
    let z = model.new_int_var([(0, 40)]);
    model.add_le([(2, x), (3, y), (4, z)], 100);
    model.maximize([(5, x), (4, y), (6, z)]);

    let params = SatParameters {
        num_search_workers: Some(4),
        max_time_in_seconds: Some(5.0),
        ..Default::default()
    };

    let callbacks = AtomicUsize::new(0);
    let response = model.solve_with_observer(
        |_sol| {
            callbacks.fetch_add(1, Ordering::Relaxed);
            true
        },
        Some(&params),
    );

    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert!(callbacks.load(Ordering::Relaxed) >= 1);
}

/// Verifies that a panic inside an observer running on an OR-Tools C++ worker
/// thread is caught before crossing the `noexcept` FFI boundary, halts all workers,
/// and resumes cleanly with its original payload on the calling Rust thread.
#[test]
fn observer_panic_is_caught_and_resumed_cleanly_without_aborting_cpp() {
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let y = model.new_int_var([(0, 20)]);
    model.add_ne(x, y);
    model.maximize([(1, x), (2, y)]);

    let params = SatParameters {
        num_search_workers: Some(4),
        ..Default::default()
    };

    let calls = AtomicUsize::new(0);
    let panic_result = panic::catch_unwind(AssertUnwindSafe(|| {
        model.solve_with_observer(
            |_sol| {
                let prev = calls.fetch_add(1, Ordering::SeqCst);
                panic!("observer intentional panic on call {prev}");
            },
            Some(&params),
        )
    }));

    let err = panic_result.expect_err("expected panic from observer to propagate to caller");
    let msg = err
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| err.downcast_ref::<&str>().copied())
        .unwrap_or("<non-string panic>");
    assert_eq!(msg, "observer intentional panic on call 0");
    assert_eq!(
        calls.load(Ordering::SeqCst),
        1,
        "observer must not be invoked again once a panic occurs"
    );
}

/// Verifies that malformed protos crafted via `proto_mut()` fail cleanly across
/// validation, solving, stats, and feasibility checks without crashing C++.
#[test]
fn malformed_proto_mut_models_do_not_crash_cpp() {
    let mut cases: Vec<(&str, CpModelBuilder)> = Vec::new();

    // 1. Odd-length variable domain.
    let mut odd_domain = CpModelBuilder::default();
    odd_domain.proto_mut().variables.push(IntegerVariableProto {
        name: "odd".into(),
        domain: vec![0],
    });
    cases.push(("odd_domain", odd_domain));

    // 2. Out-of-bounds positive literal in assumptions and enforcement_literal.
    let mut oob_lit = CpModelBuilder::default();
    let x = oob_lit.new_int_var([(0, 10)]);
    let c = oob_lit.add_ge(x, 1);
    oob_lit.proto_mut().constraints[c.index()]
        .enforcement_literal
        .push(999);
    oob_lit.proto_mut().assumptions.push(999);
    cases.push(("oob_literal", oob_lit));

    // 3. `i32::MIN` in enforcement_literal and assumptions.
    let mut min_lit = CpModelBuilder::default();
    let x = min_lit.new_int_var([(0, 10)]);
    let c = min_lit.add_ge(x, 1);
    min_lit.proto_mut().constraints[c.index()]
        .enforcement_literal
        .push(i32::MIN);
    min_lit.proto_mut().assumptions.push(i32::MIN);
    cases.push(("i32_min_literal", min_lit));

    // 4. Out-of-bounds interval index in NoOverlap.
    let mut oob_interval = CpModelBuilder::default();
    oob_interval.proto_mut().constraints.push(ConstraintProto {
        constraint: Some(CstEnum::NoOverlap(NoOverlapConstraintProto {
            intervals: vec![42],
        })),
        ..Default::default()
    });
    cases.push(("oob_interval", oob_interval));

    // 5. Non-boolean IntVar (domain [0, 10]) used as an enforcement literal & assumption.
    let mut non_bool_lit = CpModelBuilder::default();
    let x = non_bool_lit.new_int_var([(0, 10)]);
    let c = non_bool_lit.add_ge(x, 1);
    non_bool_lit.proto_mut().constraints[c.index()]
        .enforcement_literal
        .push(x.index());
    non_bool_lit.proto_mut().assumptions.push(x.index());
    cases.push(("non_bool_enforcement_and_assumption", non_bool_lit));

    let params = SatParameters {
        num_workers: Some(1),
        ..Default::default()
    };

    for (name, model) in cases {
        assert!(
            !model.validate_cp_model().is_empty(),
            "{name}: expected non-empty validation error"
        );
        assert_eq!(
            model.solve().status(),
            CpSolverStatus::ModelInvalid,
            "{name}: solve() should return ModelInvalid"
        );
        assert_eq!(
            model.solve_with_parameters(&params).status(),
            CpSolverStatus::ModelInvalid,
            "{name}: solve_with_parameters() should return ModelInvalid"
        );
        assert!(
            model.stats().starts_with("Invalid model: "),
            "{name}: stats() should report invalid model instead of calling CpModelStats"
        );
        assert!(
            !ffi::solution_is_feasible(model.proto(), &[0]),
            "{name}: solution_is_feasible with 1 value should return false"
        );
        assert!(
            !ffi::solution_is_feasible(model.proto(), &[]),
            "{name}: solution_is_feasible with empty slice should return false"
        );
    }

    // Verify multiple enforcement literals on an interval constraint are handled
    // safely in OR-Tools v9.15 (accepted by ValidateCpModel, no crash).
    let mut multi_interval_enf = CpModelBuilder::default();
    let a = multi_interval_enf.new_bool_var();
    let b = multi_interval_enf.new_bool_var();
    let expr = |v: i64| {
        Some(LinearExpressionProto {
            offset: v,
            ..Default::default()
        })
    };
    multi_interval_enf
        .proto_mut()
        .constraints
        .push(ConstraintProto {
            enforcement_literal: vec![a.index(), b.index()],
            constraint: Some(CstEnum::Interval(IntervalConstraintProto {
                start: expr(0),
                size: expr(3),
                end: expr(3),
            })),
            ..Default::default()
        });
    assert!(multi_interval_enf.validate_cp_model().is_empty());
    assert_eq!(multi_interval_enf.solve().status(), CpSolverStatus::Optimal);
}
