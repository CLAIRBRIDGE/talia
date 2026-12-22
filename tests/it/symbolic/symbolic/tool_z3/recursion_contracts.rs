use super::*;

const DOWN: &str = "fn down(n: Int) -> Int\n  requires n <= 3\n  decreases n\n{\n  if n <= 0 { 0 } else { down(n - 1) }\n}\n";
const DOWN_INNER: &str = "fn down(n: Int) -> Int\n  requires n >= 0\n  decreases n\n{\n  if n == 0 { 0 } else { if n == 1 { down(n - 2) + 0 } else { down(n - 1) } }\n}\n";
const DOWN_RANGED: &str =
    "fn down(n: 0..9) -> Int\n  requires n <= 3\n{\n  if n == 0 { 0 } else { down(n - 1) }\n}\n";
const DOWN_NOT_TWO: &str =
    "fn down(n: 0..9) -> Int\n  requires n != 2\n{\n  if n == 0 { 0 } else { down(n - 1) }\n}\n";
const SAME: &str =
    "fn g(n: Int, k: Int) -> Int\n  decreases n\n{\n  if k == 0 { 0 } else { g(n, k - 1) }\n}\n";
const SAME_RANGED: &str =
    "fn g(n: 0..3, k: 0..2) -> Int\n  decreases n\n{\n  if k == 0 { 0 } else { g(n, k - 1) }\n}\n";
const NEGATIVE: &str =
    "fn f(n: Int) -> Int\n  decreases n\n{\n  if n <= -3 { 0 } else { f(n - 1) }\n}\n";
const NATURAL: &str = "fn f(n: Int) -> Int {\n  if n == -3 { 0 } else { f(n - 1) }\n}\n";
const NATURAL_RANGED: &str = "fn f(n: -5..3) -> Int {\n  if n == -3 { 0 } else { f(n - 1) }\n}\n";
const STEP_X: &str = "state x: 0..9\nstate r: Int\ninit { x = 0\n       r = 0 }\nstep { next { x' = if x < LIMIT { x + 1 } else { x }\n              r' = if x == 1 || x >= 3 { down(x) } else { 0 } } }\nspec main {}\n";
const STEP_K: &str = "state k: 0..2\nstate result: Int\ninit { k = START\n       result = 0 }\nstep { next { result' = CALL } }\nspec main {}\n";

fn in_init(function: &str, call: &str) -> String {
    format!(
        "{function}state result: Int\ninit {{ result = {call} }}\nstep {{ next {{}} }}\nspec main {{}}\n"
    )
}

fn unreached(function: &str, call: &str) -> String {
    format!(
        "{function}state result: Int\ninit {{ result = 0 }}\nstep {{ next {{ result' = if result == 7 {{ {call} }} else {{ 0 }} }} }}\nspec main {{}}\n"
    )
}

fn engines(source: &str, length: usize) -> (trace::Report, trace::Report) {
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    let native = explore::check(&compilation.source, &checked, jobs);
    let z3 = symbolic::check(
        &compilation.source,
        &checked,
        jobs,
        length,
        Duration::from_secs(30),
        2048,
        None,
    );
    (native, z3)
}

#[test]
fn z3_recursive_contracts_are_the_located_errors_of_native() {
    let test = "z3_recursive_contracts_are_the_located_errors_of_native";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let requires = "violates requires";
    let cases = [
        (
            in_init(DOWN, "down(5)"),
            2,
            "8:17: call to 'down'",
            requires,
        ),
        (
            in_init(DOWN_INNER, "down(1)"),
            2,
            "5:38: recursive call to 'down'",
            requires,
        ),
        (
            in_init(&DOWN_INNER.replace("n >= 0", "n != -1"), "down(1)"),
            2,
            "5:38: recursive call to 'down'",
            requires,
        ),
        (
            include_str!("../../../../fixtures/contracts/recursion_requires_violation.tal")
                .to_owned(),
            2,
            "5:26: recursive call to 'countdown'",
            requires,
        ),
        (
            DOWN_RANGED.to_owned()
                + &STEP_X
                    .replace("LIMIT", "9")
                    .replace("if x == 1 || x >= 3 { down(x) } else { 0 }", "down(x)"),
            6,
            "11:20: call to 'down'",
            requires,
        ),
        (
            DOWN_NOT_TWO.to_owned() + &STEP_X.replace("LIMIT", "9"),
            6,
            "4:26: recursive call to 'down'",
            requires,
        ),
        (
            in_init(SAME, "g(3, 2)"),
            2,
            "4:26: recursive call to 'g'",
            "does not decrease",
        ),
        (
            SAME_RANGED.to_owned() + &STEP_K.replace("START", "2").replace("CALL", "g(3, k)"),
            2,
            "4:26: recursive call to 'g'",
            "does not decrease",
        ),
        (
            include_str!("../../../../fixtures/contracts/recursion_decreases_violation.tal")
                .to_owned(),
            2,
            "4:26: recursive call to 'grow'",
            "does not decrease",
        ),
        (
            in_init(NEGATIVE, "f(0)"),
            2,
            "4:27: recursive call to 'f'",
            "has a negative decreases measure",
        ),
        (
            in_init(NATURAL, "f(0)"),
            2,
            "2:27: recursive call to 'f'",
            "does not structurally shrink parameter 'n'",
        ),
        (
            NATURAL_RANGED.to_owned() + &STEP_K.replace("START", "0").replace("CALL", "f(k)"),
            2,
            "2:27: recursive call to 'f'",
            "does not structurally shrink parameter 'n'",
        ),
    ];
    for (source, length, place, message) in cases {
        let (native, z3) = engines(&source, length);
        let expected = format!("symbolic-test.tal:{place} {message}");
        for report in [&native, &z3] {
            let job = &report.jobs[0];
            assert_eq!(
                job.actual,
                trace::Actual::ToolError,
                "{source}\n{report:#?}"
            );
            assert!(
                job.error.as_deref().unwrap_or_default().contains(&expected),
                "{expected}\n{source}\n{report:#?}"
            );
        }
    }
}

#[test]
fn z3_recursive_contract_twins_hold() {
    if support::skip_without("Z3", z3_available(), "z3_recursive_contract_twins_hold") {
        return;
    }
    let sources = [
        in_init(DOWN, "down(3)"),
        unreached(DOWN, "down(5)"),
        unreached(DOWN_INNER, "down(1)"),
        unreached(&DOWN_INNER.replace("n >= 0", "n != -1"), "down(1)"),
        DOWN_NOT_TWO.to_owned() + &STEP_X.replace("LIMIT", "1"),
        in_init(&SAME.replace("g(n, k - 1)", "g(n - 1, k - 1)"), "g(3, 2)"),
        unreached(SAME, "g(3, 2)"),
        SAME_RANGED.to_owned() + &STEP_K.replace("START", "0").replace("CALL", "g(3, k)"),
        in_init(&NATURAL.replace("-3", "0"), "f(3)"),
        unreached(NATURAL, "f(0)"),
    ];
    for source in sources {
        let (native, z3) = engines(&source, 4);
        for (report, holds) in [
            (&native, trace::Actual::Holds),
            (&z3, trace::Actual::BoundedHolds),
        ] {
            assert!(
                report.jobs.iter().all(|job| job.actual == holds),
                "{source}\n{report:#?}"
            );
        }
    }
}

#[test]
fn z3_refuses_a_recursion_whose_measure_it_cannot_bound() {
    let test = "z3_refuses_a_recursion_whose_measure_it_cannot_bound";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let source = "fn f(n: 0..3, s: Set(0..2)) -> Int\n  decreases n + set.size(s)\n{\n  if n == 0 { 0 } else { f(n - 1, s) }\n}\nstate x: 0..3\nstate seen: Set(0..2)\ninit { x = 3\n       seen = set.of(1) }\nstep { next { x' = if x > 0 { x - 1 } else { x }\n              seen' = seen } }\ninvariant small { f(x, seen) == 0 }\nspec main {}\n";
    let (native, z3) = engines(source, 2);
    assert!(
        native
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds),
        "{native:#?}"
    );
    let expected = "symbolic-test.tal:1:1: recursive function 'f' is not supported on the symbolic engine (Z3) yet: the largest starting value of its decreases measure is not fixed by a range, constant, scenario value, or call-site value";
    for job in &z3.jobs {
        assert_eq!(job.actual, trace::Actual::ToolError, "{z3:#?}");
        assert!(
            job.error.as_deref().unwrap_or_default().contains(expected),
            "{z3:#?}"
        );
    }
}
