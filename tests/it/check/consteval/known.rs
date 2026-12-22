use super::run::{self, Case, Tally};
use super::types::Ty;

fn agree(extra: &str, constants: &[(&str, Ty)]) {
    let cases = constants
        .iter()
        .enumerate()
        .map(|(index, (text, ty))| Case {
            name: format!("c{index}"),
            ty: ty.clone(),
            text: text.to_string(),
            forms: Vec::new(),
        })
        .collect();
    let rows = run::evaluate_with(cases, extra).unwrap();
    let mut tally = Tally::default();
    tally.add(&rows);
    assert!(tally.faults.is_empty(), "{}", tally.faults.join("\n"));
}

#[test]
fn compile_time_range_equals_the_same_set() {
    agree(
        "",
        &[
            ("((1 .. 3) == {3, 1, 2})", Ty::Bool),
            ("((2 .. 1) == (5 .. 4))", Ty::Bool),
            ("(set.range(0, 1) == {1, 0})", Ty::Bool),
            ("{(1 .. 2), {2, 1}}", Ty::set(Ty::set(Ty::Int))),
        ],
    );
}

#[test]
fn compile_time_modulo_has_no_value_for_a_divisor_below_one() {
    agree(
        "",
        &[
            ("(7 % (-2))", Ty::Int),
            ("int.mod(7, (-2))", Ty::Int),
            ("((-7) % 2)", Ty::Int),
        ],
    );
}

#[test]
fn compile_time_calls_an_authored_min() {
    agree(
        "fn min(a: Int, b: Int) -> Int { a + b }\n\n",
        &[("min(1, 2)", Ty::Int), ("max(1, 2)", Ty::Int)],
    );
}

#[test]
fn z3_folding_map_equality_ignores_entry_order() {
    agree(
        "",
        &[
            ("({1: 2, 3: 4} == {3: 4, 1: 2})", Ty::Bool),
            ("({1: 2, 3: 4} != {3: 4, 1: 2})", Ty::Bool),
            (
                "{{1: True, 3: False}, {3: False, 1: True}}",
                Ty::set(Ty::map(Ty::Int, Ty::Bool)),
            ),
            (
                "({\"b\": Zed, \"a\": Mid} == {\"a\": Mid, \"b\": Zed})",
                Ty::Bool,
            ),
        ],
    );
}

#[test]
fn z3_folding_negation_overflows_as_native_does() {
    agree(
        "",
        &[
            ("(-((-9223372036854775807) - 1))", Ty::Int),
            ("(-(-9223372036854775807))", Ty::Int),
        ],
    );
}

#[test]
fn repeated_map_key_has_no_value_on_any_evaluator() {
    let cases = [
        ("({list.first([1]): 2, 1: 3})[1]", Ty::Int),
        ("({1: 2, list.first([1]): 3} == {1: 3})", Ty::Bool),
    ];
    agree("", &cases);
    let rows = run::evaluate(
        cases
            .iter()
            .enumerate()
            .map(|(index, (text, ty))| Case {
                name: format!("c{index}"),
                ty: ty.clone(),
                text: text.to_string(),
                forms: Vec::new(),
            })
            .collect(),
    )
    .unwrap();
    for row in rows {
        let super::compare::Outcome::Error(error) = &row.native else {
            panic!("{}: {:?}", row.case.text, row.native.short());
        };
        assert!(error.contains(run::REPEATED), "{error}");
    }
}

fn fairness_model(argument: &str) -> Result<talia::check::Checked, String> {
    let source = format!(
        "state x: Int\n\ninit {{ x = 0 }}\n\naction poke(s: Set(Int), n: Int) {{\n  next {{ x' = set.size(s) + n }}\n}}\n\nstep {{ poke({{1, 2}}, 1) }}\n\nspec main {{\n  allow Deadlock\n  fair poke({argument})\n}}\n"
    );
    let declarations = talia::parser::parse("fair.tal", &source).map_err(|e| e.to_string())?;
    talia::check::check(declarations).map_err(|e| e.to_string())
}

#[test]
fn fairness_argument_range_matches_the_same_set() {
    fairness_model("1 .. 2, 1").unwrap();
    fairness_model("{2, 1}, 1").unwrap();
}

#[test]
fn fairness_argument_with_a_negative_divisor_is_not_a_value() {
    let Err(error) = fairness_model("{1, 2}, 7 % (-2)") else {
        panic!("fair poke({{1, 2}}, 7 % (-2)) was accepted");
    };
    assert!(error.contains("compile-time values"), "{error}");
    fairness_model("{1, 2}, 7 % 2").unwrap();
}

mod tool_authored;
mod tool_z3;

#[test]
fn ordered_builtin_on_an_unknown_element_type_is_a_compile_error() {
    for text in [
        "const c: Bool = all x in set.to_list({}) { True }",
        "const c: Int = list.length(set.to_list({}))",
    ] {
        let source = format!(
            "{text}\n\nstate tick: Int\n\ninit {{ tick = 0 }}\n\nstep {{ next {{}} }}\n\nspec main {{ allow Deadlock }}\n"
        );
        let declarations = talia::parser::parse("d2.tal", &source).unwrap();
        let Err(error) = talia::check::check(declarations) else {
            panic!("{text} was accepted");
        };
        assert!(
            error.to_string().contains("set.to_list needs an order"),
            "{error}"
        );
    }
}

#[test]
fn z3_folding_refuses_a_range_wider_than_the_compile_time_limit() {
    let cases = vec![
        Case {
            name: "c0".into(),
            ty: Ty::Bool,
            text: "(5 in (0 .. 1000000))".into(),
            forms: Vec::new(),
        },
        Case {
            name: "c1".into(),
            ty: Ty::Bool,
            text: "(5 in (0 .. 100000))".into(),
            forms: Vec::new(),
        },
    ];
    let rows = run::evaluate_with(cases, "").unwrap();
    assert!(
        matches!(rows[0].symbolic, super::compare::Outcome::Refused(_)),
        "{:?}",
        rows[0].symbolic
    );
    assert_eq!(
        rows[1].symbolic,
        super::compare::Outcome::Value("True".into())
    );
}
