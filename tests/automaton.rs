use cp_sat::builder::{AutomatonTransition, CpModelBuilder, LinearExpr};
use cp_sat::proto::CpSolverStatus;

#[test]
fn automaton_forbids_consecutive_ones() {
    let mut model = CpModelBuilder::default();
    let vars: Vec<_> = (0..5).map(|_| model.new_bool_var()).collect();

    // State 0: previous value was 0 (or start); state 1: previous value was 1.
    // Forbid two consecutive 1s.
    model.add_automaton(
        vars.iter().copied(),
        0,
        [0, 1],
        [
            AutomatonTransition {
                tail: 0,
                label: 0,
                head: 0,
            },
            AutomatonTransition {
                tail: 0,
                label: 1,
                head: 1,
            },
            AutomatonTransition {
                tail: 1,
                label: 0,
                head: 0,
            },
        ],
    );
    model.maximize(vars.iter().copied().collect::<LinearExpr>());

    assert_eq!("", model.validate_cp_model());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    let values: Vec<bool> = vars.iter().map(|v| v.solution_value(&response)).collect();
    assert_eq!(values, vec![true, false, true, false, true]);
}

#[test]
fn automaton_infeasible() {
    let mut model = CpModelBuilder::default();
    let vars: Vec<_> = (0..2).map(|_| model.new_int_var([(0, 1)])).collect();

    // No path of length 2 can reach final state 3.
    model.add_automaton(
        vars,
        0,
        [3],
        [
            AutomatonTransition {
                tail: 0,
                label: 0,
                head: 1,
            },
            AutomatonTransition {
                tail: 1,
                label: 0,
                head: 2,
            },
        ],
    );

    assert_eq!("", model.validate_cp_model());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Infeasible);
}

#[test]
fn automaton_with_affine_expressions_and_negated_bool() {
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(0, 5)]);
    let b = model.new_bool_var();

    // Step 0: 2*x + 1 must be 7 -> x = 3
    // Step 1: !b must be 1 -> b = false
    model.add_automaton(
        [LinearExpr::from((2, x)) + 1, LinearExpr::from(!b)],
        0,
        [2],
        [
            AutomatonTransition {
                tail: 0,
                label: 7,
                head: 1,
            },
            AutomatonTransition {
                tail: 1,
                label: 1,
                head: 2,
            },
        ],
    );

    assert_eq!("", model.validate_cp_model());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(3, x.solution_value(&response));
    assert!(!b.solution_value(&response));
}

#[test]
fn automaton_with_negative_labels() {
    let mut model = CpModelBuilder::default();
    let x = model.new_int_var([(-2, 2)]);
    let y = model.new_int_var([(-2, 2)]);

    model.add_automaton(
        [x, y],
        0,
        [2],
        [
            AutomatonTransition {
                tail: 0,
                label: -2,
                head: 1,
            },
            AutomatonTransition {
                tail: 1,
                label: -1,
                head: 2,
            },
        ],
    );

    assert_eq!("", model.validate_cp_model());
    let response = model.solve();
    assert_eq!(response.status(), CpSolverStatus::Optimal);
    assert_eq!(-2, x.solution_value(&response));
    assert_eq!(-1, y.solution_value(&response));
}

#[test]
fn automaton_duplicate_outgoing_label_is_invalid() {
    let mut model = CpModelBuilder::default();
    let x = model.new_bool_var();

    model.add_automaton(
        [x],
        0,
        [1, 2],
        [
            AutomatonTransition {
                tail: 0,
                label: 1,
                head: 1,
            },
            AutomatonTransition {
                tail: 0,
                label: 1,
                head: 2,
            },
        ],
    );

    assert!(!model.validate_cp_model().is_empty());
}

#[test]
fn automaton_constraint_name() {
    let mut model = CpModelBuilder::default();
    let x = model.new_bool_var();
    let cst = model.add_automaton(
        [x],
        0,
        [1],
        [AutomatonTransition {
            tail: 0,
            label: 1,
            head: 1,
        }],
    );
    model.set_constraint_name(cst, "automaton_test");
    assert_eq!("automaton_test", model.constraint_name(cst));
}
