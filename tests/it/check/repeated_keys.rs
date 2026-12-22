use std::process::Command;
use talia::{check, parser};

mod tool_tlc;
mod tool_z3;

const FOLDER: &str = "tests/fixtures/repeated-keys";

const ERRORS: &[(&str, &str, &str)] = &[
    ("init_param", "4:13", "4:20"),
    ("step_state", "12:11", "12:18"),
    ("derived_value", "9:18", "9:27"),
    ("function_result", "2:45", "2:51"),
    ("record_field", "15:22", "15:28"),
    ("tuple_keys", "12:11", "12:22"),
    ("record_keys", "15:11", "15:30"),
    ("third_key", "12:11", "12:23"),
    ("all_equal", "12:11", "12:17"),
];

const HOLDS: &[&str] = &["holds_distinct", "update_last_wins"];

fn message(file: &str, first: &str) -> String {
    format!("map literal repeats a key; first key at {file}:{first}")
}

fn run(name: &str, arguments: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .arg(format!("{FOLDER}/{name}.tal"))
        .output()
        .unwrap()
}

const INSTANCE: &str = "keyed.tal[tests/fixtures/repeated-keys/instance/";
const INSTANCE_CONSTANT: &str = "constant.tal::one]:6:20: map literal repeats a key; first key at \
                                 tests/fixtures/repeated-keys/instance/constant.tal:4:22";
const INSTANCE_PARAMETER: &str = "parameter.tal::one]:6:20: map literal repeats a key; first key \
                                  at tests/fixtures/repeated-keys/instance/parameter.tal:6:22";

pub(super) fn jobs(name: &str, arguments: &[&str]) -> Vec<(String, String, String)> {
    let output = run(name, arguments);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|_| {
        panic!(
            "{name}: no report\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{name}: {report}"))
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap_or_default().to_string(),
                job["actual"].as_str().unwrap_or_default().to_string(),
                job["error"].as_str().unwrap_or_default().to_string(),
            )
        })
        .collect()
}

pub(super) fn wrong_rows(engine: &str, arguments: &[&str], holds: &str) -> Vec<String> {
    let mut wrong = vec![];
    for (name, first, second) in ERRORS {
        let file = format!("{FOLDER}/{name}.tal");
        let expected = format!("{file}:{second}: {}", message(&file, first));
        let jobs = jobs(name, arguments);
        let errors = jobs
            .iter()
            .filter(|job| job.1 == "ToolError")
            .collect::<Vec<_>>();
        if errors.is_empty() || errors.iter().any(|job| !job.2.contains(&expected)) {
            wrong.push(format!("{name} {engine}: want {expected}\n  got {jobs:?}"));
        }
    }
    for name in HOLDS {
        let jobs = jobs(name, arguments);
        if jobs.is_empty() || jobs.iter().any(|job| job.1 != holds) {
            wrong.push(format!("{name} {engine}: want {holds}\n  got {jobs:?}"));
        }
    }
    let output = run("instance/constant", arguments);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let expected = format!("{INSTANCE}{INSTANCE_CONSTANT}");
    if output.status.code() != Some(2) || !text.contains(&expected) {
        wrong.push(format!(
            "instance/constant {engine}: want {expected}\n  got {output:?}"
        ));
    }
    let jobs = jobs("instance/parameter", arguments);
    let expected = format!("{INSTANCE}{INSTANCE_PARAMETER}");
    let errors = jobs
        .iter()
        .filter(|job| job.1 == "ToolError")
        .collect::<Vec<_>>();
    if errors.is_empty() || errors.iter().any(|job| !job.2.contains(&expected)) {
        wrong.push(format!(
            "instance/parameter {engine}: want {expected}\n  got {jobs:?}"
        ));
    }
    wrong
}

#[test]
fn computed_repeated_keys_are_a_located_error_on_native() {
    let wrong = wrong_rows("native", &["--engine", "native"], "Holds");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const TAIL: &str = "\nstate tick: Int\n\ninit { tick = 0 }\n\nstep { next {} }\n\n\
                    spec main { allow Deadlock }\n";

fn checked(source: &str) -> Result<check::Checked, String> {
    let declarations = parser::parse("keys.tal", source).map_err(|e| e.to_string())?;
    check::check(declarations).map_err(|e| e.to_string())
}

fn place(source: &str, needle: &str, nth: usize) -> String {
    let (offset, _) = source.match_indices(needle).nth(nth).unwrap();
    let before = &source[..offset];
    let line = before.matches('\n').count() + 1;
    let column = offset - before.rfind('\n').map_or(0, |at| at + 1) + 1;
    format!("{line}:{column}")
}

const TYPES: &str = "type Color {\n  Red\n  Blue\n}\n\ntype Pt {\n  Pt(a: Int, b: Int)\n}\n\n\
                     const k = 3\n\nfn f(a: Int) -> Int { a + 1 }\n\n";

#[test]
fn equal_constant_keys_are_a_compile_error() {
    let cases: &[(&str, (&str, usize), (&str, usize))] = &[
        ("const m = {1: 2, 1: 3}", ("1: 2", 0), ("1: 3", 0)),
        ("const m = {1: 2, 1: 2}", ("1: 2", 0), ("1: 2", 1)),
        ("const m = {1 + 1: 0, 2: 1}", ("1 + 1", 0), ("2: 1", 0)),
        ("const m = {-1: 0, 0 - 1: 1}", ("-1", 0), ("0 - 1", 0)),
        (
            "const m = {Red: 0, Blue: 1, Red: 2}",
            ("Red: 0", 0),
            ("Red: 2", 0),
        ),
        (
            "const m = {(1, \"a\"): 0, (1, \"a\"): 1}",
            ("(1, \"a\")", 0),
            ("(1, \"a\")", 1),
        ),
        (
            "const m = {Pt(a: 1, b: 2): 0, Pt(b: 2, a: 1): 1}",
            ("Pt(a: 1", 0),
            ("Pt(b: 2", 0),
        ),
        ("const m = {\"a\": 0, \"a\": 1}", ("\"a\"", 0), ("\"a\"", 1)),
        ("const m = {k: 0, 3: 1}", ("k: 0", 0), ("3: 1", 0)),
        ("const m = {f(1): 0, 2: 1}", ("f(1)", 0), ("2: 1", 0)),
        ("const m = {{1}: 0, {1, 1}: 1}", ("{1}", 0), ("{1, 1}", 0)),
        ("const m = {1: {2: 0, 2: 1}}", ("2: 0", 0), ("2: 1", 0)),
        (
            "fn g(a: Int) -> Map(Int, Int) { {1: a, 1: 0} }",
            ("1: a", 0),
            ("1: 0", 0),
        ),
        (
            "param p: Map(Int, Int)\n\nscenario s { p = {1: 2, 1: 3} }",
            ("1: 2", 0),
            ("1: 3", 0),
        ),
        (
            "invariant i { {1: 2, 1: 3}[1] == tick }",
            ("1: 2", 0),
            ("1: 3", 0),
        ),
    ];
    let mut wrong = vec![];
    for (declaration, first, second) in cases {
        let source = format!("{TYPES}{declaration}\n{TAIL}");
        let expected = format!(
            "keys.tal:{}: {}",
            place(&source, second.0, second.1),
            message("keys.tal", &place(&source, first.0, first.1))
        );
        match checked(&source) {
            Err(error) if error == expected => {}
            other => wrong.push(format!(
                "{declaration}\n  want {expected}\n  got {:?}",
                other.map(|_| "no error")
            )),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn other_keys_and_forms_are_no_compile_error() {
    for declaration in [
        "const m = {1: 0, 2: 1}",
        "const m = {Red: 0, Blue: 1}",
        "const m = {Pt(a: 1, b: 2): 0, Pt(a: 2, b: 1): 1}",
        "fn g(a: Int, b: Int) -> Map(Int, Int) { {a: 1, b: 2} }",
        "fn g(a: Int) -> Map(Int, Int) { {a: 1, a + 0: 2} }",
        "fn g(a: Int, b: Int) -> Map((Int, Int), Int) { {(a, b): 1, (b, a): 2} }",
        "fn g(a: Int) -> Map(Int, Int) { {set.size({v in {a} | v > 0}): 1, set.size({v in {a} | v > 0}): 2} }",
        "param p: Int\n\nscenario s { p = 1 }\n\nconst m = {p: 0, 1: 1}",
        "const m = {..{1: 2}, 1: 3, 1: 4}",
        "const m = map.insert({1: 2}, 1, 3)",
        "const m = {x in {1, 1} |-> x}",
    ] {
        let source = format!("{TYPES}{declaration}\n{TAIL}");
        if let Err(error) = checked(&source) {
            panic!("{declaration}: {error}");
        }
    }
}

fn text(source: &str, tla_passes: talia::backend::TlaPasses) -> (String, Vec<&'static str>) {
    let checked = checked(source).unwrap();
    let options = talia::backend::CompileOptions {
        tla_passes,
        ..Default::default()
    };
    let compilation = talia::backend::compile_with_options(&checked, "Model", options).unwrap();
    let rules = compilation
        .target
        .ledger
        .entries
        .iter()
        .map(|fact| fact.rule)
        .collect();
    (compilation.artifacts.source, rules)
}

#[test]
fn proven_distinct_keys_are_a_ledger_entry() {
    use talia::backend::TlaPasses;
    let source = "const nodes = 1..3\nstate m: Map(Int, Int)\ninit { m = {0: 0} }\n\
                  action put(p: Int, q: Int) { next { m' = {p: 1, q: 2} } }\n\
                  step { choose p in nodes { choose q in nodes - {p} { put(p, q) } } }\n\
                  spec main {}\n";
    let (default, rules) = text(source, TlaPasses::default());
    assert!(!default.contains("map literal repeats a key"), "{default}");
    assert_eq!(
        rules
            .iter()
            .filter(|rule| **rule == "distinct-keys")
            .count(),
        1,
        "{rules:?}"
    );
    let (facts, _) = text(source, TlaPasses::facts());
    assert!(
        facts.contains("talia internal: emitter fact failed: distinct-keys at keys.tal:4:"),
        "{facts}"
    );
    let (reference, rules) = text(source, TlaPasses::no_proofs());
    assert!(rules.is_empty(), "{rules:?}");
    assert!(
        reference.contains("keys.tal:4:49: map literal repeats a key; first key at keys.tal:4:43"),
        "{reference}"
    );
}

#[test]
fn closed_distinct_keys_keep_the_old_text_in_every_mode() {
    use talia::backend::TlaPasses;
    let source = format!(
        "{TYPES}const m = {{1: 0, -1: 1, 2: 2}}\n\nconst n = {{(1, Red): 0, (1, Blue): 1}}\n\n\
         const r = {{Pt(a: 1, b: 2): 0, Pt(a: 2, b: 1): 1, Pt(a: k, b: 0): 2}}\n\n\
         const s = {{{{1}}: 0, {{1, 2}}: 1, {{2, 2}}: 2}}\n\nconst l = {{[1]: 0, [1, 2]: 1, [2]: 2}}\n\n\
         invariant used {{ m[1] + n[(1, Red)] + r[Pt(a: 1, b: 2)] + s[{{1}}] + l[[1]] == 0 }}\n{TAIL}"
    );
    for passes in [
        TlaPasses::default(),
        TlaPasses::facts(),
        TlaPasses::no_proofs(),
    ] {
        let (text, rules) = text(&source, passes);
        assert!(!text.contains("map literal repeats a key"), "{text}");
        assert!(!rules.contains(&"distinct-keys"), "{rules:?}");
    }
}

#[test]
fn same_expression_keys_are_a_compile_error() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "fn g(a: Int) -> Map(Int, Int) { {a: 1, a: 2} }",
            "a: 1",
            "a: 2",
        ),
        (
            "fn g(a: Int) -> Map(Int, Int) { {a + 1: 1, a + 1: 2} }",
            "a + 1: 1",
            "a + 1: 2",
        ),
        (
            "fn g(a: Int) -> Map(Int, Int) { {f(a): 1, f(a): 2} }",
            "f(a): 1",
            "f(a): 2",
        ),
        (
            "fn g(r: Pt) -> Map(Int, Int) { {r.a: 1, r.a: 2} }",
            "r.a: 1",
            "r.a: 2",
        ),
        (
            "fn g(xs: List(Int)) -> Map(Int, Int) { {xs[0]: 1, xs[0]: 2} }",
            "xs[0]: 1",
            "xs[0]: 2",
        ),
        (
            "fn g(a: Int, b: Int) -> Map((Int, Int), Int) { {(a, b): 1, (a, b): 2} }",
            "(a, b): 1",
            "(a, b): 2",
        ),
        (
            "fn g(x: Int) -> Map(Pt, Int) { {Pt(a: x, b: 1): 1, Pt(b: 1, a: x): 2} }",
            "Pt(a: x",
            "Pt(b: 1",
        ),
        (
            "fn g(a: Int) -> Map(Int, Int) { {(a): 1, a: 2} }",
            "(a): 1",
            "a: 2",
        ),
        (
            "fn g(a: Int, b: Int) -> Map(Int, Int) { {a: 1, b: 2, a: 3} }",
            "a: 1",
            "a: 3",
        ),
        (
            "fn g(s: Set(Int)) -> Map(Int, Int) { {pick s: 1, pick s: 2} }",
            "pick s: 1",
            "pick s: 2",
        ),
        (
            "invariant i { {tick: 1, tick: 2}[tick] == 1 }",
            "tick: 1",
            "tick: 2",
        ),
        (
            "invariant i { all v in {1, 2} { {v: 1, v: 2}[v] == 1 } }",
            "v: 1",
            "v: 2",
        ),
        (
            "action never {\n  require False\n  next { tick' = {tick: 1, tick: 2}[tick] }\n}",
            "tick: 1",
            "tick: 2",
        ),
    ];
    let mut wrong = vec![];
    for (declaration, first, second) in cases {
        let source = format!("{TYPES}{declaration}\n{TAIL}");
        let expected = format!(
            "keys.tal:{}: {}",
            place(&source, second, 0),
            message("keys.tal", &place(&source, first, 0))
        );
        match checked(&source) {
            Err(error) if error == expected => {}
            other => wrong.push(format!(
                "{declaration}\n  want {expected}\n  got {:?}",
                other.map(|_| "no error")
            )),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn next_state_keys_are_left_to_the_runtime_check() {
    let source = "state tick: Int\nstate m: Map(Int, Int)\ninit {\n  tick = 0\n  m = {0: 0}\n}\n\
                  step {\n  next {\n    tick' = 1\n    m' = {tick': 0, tick': 1}\n  }\n}\n\
                  spec main { allow Deadlock }\n";
    if let Err(error) = checked(source) {
        panic!("{error}");
    }
}
