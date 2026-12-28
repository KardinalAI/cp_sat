use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};

use cp_sat::builder::{sufficient_assumptions, BoolVar, CpModelBuilder, IntVar};
use cp_sat::proto::{
    constraint_proto::Constraint as CstEnum, ConstraintProto, CpSolverResponse, CpSolverStatus,
    LinearConstraintProto, SatParameters,
};

#[test]
fn only_enforce_if_positive_literal() {
    // When `a` is false, `x >= 10` is not enforced so minimizing x yields 0.
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let a = model.new_bool_var();
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, [a]);
    model.add_and([!a]);
    model.minimize(x);
    assert!(model.validate_cp_model().is_empty());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 0);

    // When `a` is true, `x >= 10` is enforced so minimizing x yields 10.
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let a = model.new_bool_var();
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, [a]);
    model.add_and([a]);
    model.minimize(x);
    assert!(model.validate_cp_model().is_empty());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 10);
}

#[test]
fn only_enforce_if_negated_literal() {
    // When `a` is false (!a is true), `x >= 10` is enforced so minimizing x yields 10.
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let a = model.new_bool_var();
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, [!a]);
    assert!((!a).index() < 0, "negated literal index should be negative");
    assert_eq!(
        model.proto().constraints[c.index()].enforcement_literal,
        vec![(!a).index()]
    );
    model.add_and([!a]);
    model.minimize(x);
    assert!(model.validate_cp_model().is_empty());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 10);

    // When `a` is true (!a is false), `x >= 10` is ignored so minimizing x yields 0.
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let a = model.new_bool_var();
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, [!a]);
    model.add_and([a]);
    model.minimize(x);
    assert!(model.validate_cp_model().is_empty());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 0);
}

#[test]
fn only_enforce_if_chaining_appends_conjunction() {
    for (a_val, b_val, expected_x) in [(true, false, 0), (false, true, 0), (true, true, 10)] {
        let mut model = CpModelBuilder::default();
        let x = model.new_int_var([(0, 20)]);
        let a = model.new_bool_var();
        let b = model.new_bool_var();
        let c = model.add_ge(x, 10);
        model.only_enforce_if(c, [a]);
        model.only_enforce_if(c, [b]);
        assert_eq!(
            model.proto().constraints[c.index()].enforcement_literal,
            vec![a.index(), b.index()],
            "chained only_enforce_if calls must append, not overwrite"
        );
        model.add_and([if a_val { a } else { !a }, if b_val { b } else { !b }]);
        model.minimize(x);
        assert!(model.validate_cp_model().is_empty());
        let response = model.solve();
        assert_eq!(response.status(), CpSolverStatus::Optimal);
        assert_eq!(x.solution_value(&response), expected_x);
    }

    // Multi-literal single call including a negated literal: `a && !b => x >= 10`.
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let a = model.new_bool_var();
    let b = model.new_bool_var();
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, [a, !b]);
    assert_eq!(
        model.proto().constraints[c.index()].enforcement_literal,
        vec![a.index(), (!b).index()]
    );
    model.add_and([a, !b]);
    model.minimize(x);
    assert!(model.validate_cp_model().is_empty());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 10);
}

#[test]
fn assumptions_unsat_core_sample() {
    // Port of OR-Tools assumptions_sample_sat:
    // a => x > y, b => y > z, c => z > x (conflicting cycle), d => w == 1 (unrelated).
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 10)]);
    let y = model.new_int_var([(0, 10)]);
    let z = model.new_int_var([(0, 10)]);
    let w = model.new_int_var([(0, 10)]);
    let a = model.new_bool_var();
    let b = model.new_bool_var();
    let c = model.new_bool_var();
    let d = model.new_bool_var();

    let c1 = model.add_gt(x, y);
    model.only_enforce_if(c1, [a]);
    let c2 = model.add_gt(y, z);
    model.only_enforce_if(c2, [b]);
    let c3 = model.add_gt(z, x);
    model.only_enforce_if(c3, [c]);
    let c4 = model.add_eq(w, 1);
    model.only_enforce_if(c4, [d]);

    model.add_assumptions([a, b, c, d]);
    assert!(model.validate_cp_model().is_empty());

    let params = SatParameters {
        num_workers: Some(1),
        ..Default::default()
    };
    let response = model.solve_with_parameters(&params);
    assert_eq!(response.status(), CpSolverStatus::Infeasible);

    let core: HashSet<BoolVar> = sufficient_assumptions(&response).into_iter().collect();
    assert_eq!(core, HashSet::from([a, b, c]));
}

#[test]
fn assumptions_negated_literal_and_clear() {
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 10)]);
    let y = model.new_int_var([(0, 10)]);
    let a = model.new_bool_var();
    let b = model.new_bool_var();

    let c1 = model.add_gt(x, y);
    model.only_enforce_if(c1, [a]);
    let c2 = model.add_gt(y, x);
    model.only_enforce_if(c2, [!b]);

    assert!((!b).index() < 0);
    model.add_assumption(a);
    model.add_assumption(!b);
    assert!(model.validate_cp_model().is_empty());

    let params = SatParameters {
        num_workers: Some(1),
        ..Default::default()
    };
    let response = model.solve_with_parameters(&params);
    assert_eq!(response.status(), CpSolverStatus::Infeasible);

    let core: HashSet<BoolVar> = sufficient_assumptions(&response).into_iter().collect();
    assert_eq!(core, HashSet::from([a, !b]));

    model.clear_assumptions();
    assert!(model.proto().assumptions.is_empty());
    let response = model.solve_with_parameters(&params);
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert!(sufficient_assumptions(&response).is_empty());
}

#[test]
fn proto_mut_and_handle_indices() {
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 100)]);
    let b = model.new_bool_var();
    let iv = model.new_fixed_size_interval_var(x, 5);
    let c = model.add_ge(x, 10);

    assert!(b.index() >= 0);
    assert_eq!((!b).index(), -b.index() - 1);
    assert!(x.index() >= 0);
    assert!(iv.index() >= 0);
    assert!(c.index() < model.proto().constraints.len());

    model.proto_mut().name = "custom_proto".into();
    model.proto_mut().constraints.push(ConstraintProto {
        constraint: Some(CstEnum::Linear(LinearConstraintProto {
            vars: vec![x.index()],
            coeffs: vec![1],
            domain: vec![i64::MIN, 25],
        })),
        ..Default::default()
    });
    model.maximize(x);

    assert!(model.validate_cp_model().is_empty());
    assert_eq!(model.proto().name, "custom_proto");

    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 25);
}

#[test]
fn optional_fixed_size_interval_accepts_negated_presence() {
    let mut model = CpModelBuilder::default();
    let start = model.new_int_var([(0, 10)]);
    let p = model.new_bool_var();
    let iv = model.new_optional_fixed_size_interval(start, 4, !p);

    assert_eq!(
        model.proto().constraints[usize::from(iv)].enforcement_literal,
        vec![(!p).index()]
    );
    assert!(model.validate_cp_model().is_empty());
}

#[test]
fn new_optional_interval_respects_presence_in_no_overlap() {
    // Positive presence: overlapping pinned [0, 5] intervals are infeasible when
    // present, and feasible when absent.
    for (present, expected_status) in [
        (true, CpSolverStatus::Infeasible),
        (false, CpSolverStatus::Optimal),
    ] {
        let mut model = CpModelBuilder::default();
        let s1 = model.new_int_var([(0, 0)]);
        let d1 = model.new_int_var([(5, 5)]);
        let e1 = model.new_int_var([(5, 5)]);
        let iv1 = model.new_interval_var(s1, d1, e1);

        let s2 = model.new_int_var([(0, 0)]);
        let d2 = model.new_int_var([(5, 5)]);
        let e2 = model.new_int_var([(5, 5)]);
        let p = model.new_bool_var();
        let iv2 = model.new_optional_interval(s2, d2, e2, p);
        assert_eq!(
            model.proto().constraints[usize::from(iv2)].enforcement_literal,
            vec![p.index()]
        );
        model.add_no_overlap([iv1, iv2]);
        model.add_and([if present { p } else { !p }]);
        assert!(model.validate_cp_model().is_empty());
        assert_eq!(model.solve().status(), expected_status);
    }

    // Negated presence (`!p`): interval is absent when `p == true` and present when `p == false`.
    for (p_val, expected_status) in [
        (false, CpSolverStatus::Infeasible),
        (true, CpSolverStatus::Optimal),
    ] {
        let mut model = CpModelBuilder::default();
        let s1 = model.new_int_var([(0, 0)]);
        let d1 = model.new_int_var([(5, 5)]);
        let e1 = model.new_int_var([(5, 5)]);
        let iv1 = model.new_interval_var(s1, d1, e1);

        let s2 = model.new_int_var([(0, 0)]);
        let d2 = model.new_int_var([(5, 5)]);
        let e2 = model.new_int_var([(5, 5)]);
        let p = model.new_bool_var();
        let iv2 = model.new_optional_interval(s2, d2, e2, !p);
        assert_eq!(
            model.proto().constraints[usize::from(iv2)].enforcement_literal,
            vec![(!p).index()]
        );
        model.add_no_overlap([iv1, iv2]);
        model.add_and([if p_val { p } else { !p }]);
        assert!(model.validate_cp_model().is_empty());
        assert_eq!(model.solve().status(), expected_status);
    }
}

#[test]
fn only_enforce_if_edge_cases() {
    // Empty iterator is a no-op (and compiles without turbofish).
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, []);
    assert!(model.proto().constraints[c.index()]
        .enforcement_literal
        .is_empty());
    model.minimize(x);
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 10);

    // Remaining `(false, false)` branch for chained `[a]` + `[b]`.
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let a = model.new_bool_var();
    let b = model.new_bool_var();
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, [a]);
    model.only_enforce_if(c, [b]);
    model.add_and([!a, !b]);
    model.minimize(x);
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 0);

    // Inactive branch for `[a, !b]` (`a && b` leaves constraint inactive).
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let a = model.new_bool_var();
    let b = model.new_bool_var();
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, [a, !b]);
    model.add_and([a, b]);
    model.minimize(x);
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 0);

    // Double negation round-trips cleanly.
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 20)]);
    let a = model.new_bool_var();
    assert_eq!((!!a).index(), a.index());
    assert!(!(!!a).is_negated());
    let c = model.add_ge(x, 10);
    model.only_enforce_if(c, [!!a]);
    model.add_and([a]);
    model.minimize(x);
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(x.solution_value(&response), 10);
}

#[test]
fn assumptions_edge_cases_and_observer() {
    let params = SatParameters {
        num_workers: Some(1),
        ..Default::default()
    };

    // Unconditionally infeasible model with assumptions returns an empty core.
    let mut model = CpModelBuilder::default();
    let a = model.new_bool_var();
    let x = model.new_int_var([(0, 0)]);
    model.add_ge(x, 5);
    model.add_assumption(a);
    let response = model.solve_with_parameters(&params);
    assert_eq!(response.status(), CpSolverStatus::Infeasible);
    assert!(sufficient_assumptions(&response).is_empty());

    // Repeated `add_assumptions` calls append rather than overwrite.
    let mut model = CpModelBuilder::default();
    let a = model.new_bool_var();
    let b = model.new_bool_var();
    model.add_assumptions([a, a]);
    model.add_assumptions([!b]);
    assert_eq!(
        model.proto().assumptions,
        vec![a.index(), a.index(), (!b).index()]
    );

    // Contradictory assumptions with observer: 0 callbacks and non-empty core.
    let mut model = CpModelBuilder::default();
    let a = model.new_bool_var();
    model.add_assumptions([a, !a]);
    let callbacks = AtomicUsize::new(0);
    let response = model.solve_with_observer(
        |_sol| {
            callbacks.fetch_add(1, Ordering::Relaxed);
            true
        },
        Some(&params),
    );
    assert_eq!(response.status(), CpSolverStatus::Infeasible);
    assert_eq!(callbacks.load(Ordering::Relaxed), 0);
    let core: HashSet<BoolVar> = sufficient_assumptions(&response).into_iter().collect();
    assert_eq!(core, HashSet::from([a, !a]));

    // Feasible model with assumptions and observer: >= 1 callback and empty core.
    model.clear_assumptions();
    model.add_assumption(a);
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
    assert!(sufficient_assumptions(&response).is_empty());
}

#[test]
fn bool_var_min_index_does_not_panic_and_is_negated() {
    let resp = CpSolverResponse {
        sufficient_assumptions_for_infeasibility: vec![i32::MIN],
        ..Default::default()
    };
    let bad = sufficient_assumptions(&resp)[0];
    assert!(bad.is_negated());
    assert_eq!((!bad).index(), i32::MAX);
    assert!(!(!bad).is_negated());
    assert_eq!(!!bad, bad);
    assert!(!format!("{bad:?}").is_empty());
}

#[test]
#[should_panic(expected = "negated literal")]
fn var_name_panics_on_negated_bool_var() {
    let mut model = CpModelBuilder::default();
    let b = model.new_bool_var_with_name("b");
    let _ = model.var_name(!b);
}

#[test]
fn proto_mut_constant_cache_self_heals_and_handle_traits() {
    let mut model = CpModelBuilder::default();
    let b = model.new_bool_var();
    assert!(IntVar::from(!b).index() < 0);

    let start = model.new_int_var([(0, 10)]);
    let iv = model.new_fixed_size_interval_var(start, 3);
    let c = model.add_ge(start, 2);
    assert_eq!(iv, iv); // Verifies Debug + PartialEq on IntervalVar.
    assert_eq!(usize::from(iv), iv.index() as usize);
    assert_eq!(usize::from(c), c.index());

    // Corrupt cached constant variable via proto_mut() on a fresh model (with no
    // prior interval referencing t1) and ensure true_var() self-heals cleanly.
    let mut cache_model = CpModelBuilder::default();
    let t1 = cache_model.true_var();
    cache_model.proto_mut().variables[t1.index() as usize].domain = vec![0, 5];
    let t2 = cache_model.true_var();
    assert_ne!(t1, t2);
    assert_eq!(
        cache_model.proto().variables[t2.index() as usize].domain,
        vec![1, 1]
    );
    assert!(cache_model.validate_cp_model().is_empty());
    let response = cache_model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert!(t2.solution_value(&response));
}
