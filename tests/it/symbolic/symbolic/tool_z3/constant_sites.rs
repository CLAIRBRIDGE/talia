use super::*;

const HEAD: &str = "type Slot { Slot(id: 0..1) }\nfn half(n: Int) -> Int\n  requires n > 0\n{\n  n // 2\n}\nstate x: Int\ninit { x = 0 }\nstep { next { x' = x } }\n";

fn property(value: &str) -> String {
    format!("{HEAD}invariant p {{ {value} }}\nspec main {{}}\n")
}

fn unreached(value: &str) -> String {
    property(&format!("if x >= 0 {{ True }} else {{ {value} }}"))
}

fn reached(value: &str) -> String {
    property(&format!("if x >= 0 {{ {value} }} else {{ True }}"))
}

fn choice(domain: &str) -> String {
    format!(
        "state y: Int\ninit {{ y = 0 }}\nstep {{ choose k in {domain} {{ next {{ y' = k }} }} }}\ninvariant p {{ y <= 5 }}\nspec main {{}}\n"
    )
}

fn engines(source: &str) -> (trace::Report, trace::Report) {
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    let native = explore::check(&compilation.source, &checked, jobs);
    let z3 = symbolic::check(
        &compilation.source,
        &checked,
        jobs,
        3,
        Duration::from_secs(30),
        2048,
        None,
    );
    (native, z3)
}

fn error_of<'a>(report: &'a trace::Report, source: &str) -> &'a str {
    let job = report.jobs.iter().find(|job| job.property == "p").unwrap();
    assert_eq!(
        job.actual,
        trace::Actual::ToolError,
        "{source}\n{report:#?}"
    );
    job.error.as_deref().unwrap_or_default()
}

const BOUNDS: [&str; 11] = [
    "3 in 0..Slot(id: 5).id",
    "3 in set.range(0, Slot(id: 5).id)",
    "2 ^ Slot(id: 5).id >= 0",
    "int.pow(2, Slot(id: 5).id) >= 0",
    "1 in {i in 0..Slot(id: 5).id | i > 0}",
    "10 in {i * 10 for i in 0..Slot(id: 5).id}",
    "{i in 0..Slot(id: 5).id |-> i}[0] == 0",
    "set.size(0..Slot(id: 5).id) >= 0",
    "3 in 0..(0 ^ 0)",
    "2 ^ Slot(..Slot(id: 0), id: 5).id >= 0",
    "3 in 0..half(0)",
];

#[test]
fn z3_constant_errors_that_no_state_reaches_hold() {
    let test = "z3_constant_errors_that_no_state_reaches_hold";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let overflow = "9223372036854775807 + 1 > 0";
    let mut sources = BOUNDS.map(unreached).to_vec();
    sources.extend([
        property("True || 3 in 0..Slot(id: 5).id"),
        property(&format!("True || ({overflow})")),
        property(&format!("False => ({overflow})")),
        property(&format!("!(False && ({overflow}))")),
        property("1 in 0..half(4)"),
        choice("(0..1) union (4..5)"),
        choice("(0..2) - {1}"),
    ]);
    for source in sources {
        let (native, z3) = engines(&source);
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
fn z3_constant_errors_that_a_state_reaches_are_the_errors_of_native() {
    let test = "z3_constant_errors_that_a_state_reaches_are_the_errors_of_native";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let mut sources = BOUNDS.map(reached).to_vec();
    sources.push(choice("((0..1) union (4..5)) - (0..5)"));
    for source in sources {
        let (native, z3) = engines(&source);
        assert_eq!(error_of(&native, &source), error_of(&z3, &source));
    }
    for value in [
        "(1 + (9223372036854775807 + 1)) * 0 == 0",
        "False || (9223372036854775807 + 1 > 0)",
    ] {
        let source = property(value);
        let (native, z3) = engines(&source);
        let place = |error: &str| error.split(": ").next().unwrap_or_default().to_owned();
        let native = error_of(&native, &source);
        let z3 = error_of(&z3, &source);
        assert_eq!(place(native), place(z3), "{native}\n{z3}");
        assert!(z3.ends_with("constant integer arithmetic overflow"), "{z3}");
    }
}
