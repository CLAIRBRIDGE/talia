use crate::support;
use std::{collections::BTreeMap, process::Command};

const PROPERTIES: &str = "invariant moved { n' != n }

invariant up { n' > n }

temporal often { always { eventually { moved } } }

temporal down { always { eventually { !up } } }

temporal still { eventually { always { !moved } } }

temporal steady { eventually { always { moved } } }

temporal rises { eventually { always { up } } }

temporal back { always { eventually { n >= 0 => moved } } }

temporal front { always { eventually { up => n == 5 } } }

temporal same { always { eventually { moved <=> n >= 0 } } }

temporal some { always { eventually { any k in 0..1 { moved && n == k } } } }

temporal arm { always { eventually { if n >= 0 { moved } else { False } } } }

temporal idle { always { eventually { n' == n } } }

temporal keeps { always { eventually { n' >= n } } }

temporal grows { eventually { always { n' > n } } }

temporal nots { eventually { always { !(n' < n) } } }
";

const TABLE: [(&str, bool, bool, &str); 14] = [
    ("often", false, true, "always { eventually { C && M } }"),
    ("down", false, true, "always { eventually { !(S || U) } }"),
    ("still", true, false, "eventually { always { !(C && M) } }"),
    ("steady", true, true, "eventually { always { S || M } }"),
    ("rises", true, false, "eventually { always { S || U } }"),
    (
        "back",
        false,
        true,
        "always { eventually { N >= 0 => C && M } }",
    ),
    (
        "front",
        false,
        true,
        "always { eventually { S || U => N == 5 } }",
    ),
    (
        "same",
        false,
        true,
        "always { eventually { (C && M && N >= 0) || (!(S || M) && !(N >= 0)) } }",
    ),
    (
        "some",
        false,
        true,
        "always { eventually { any k in 0..1 { C && M && N == k } } }",
    ),
    (
        "arm",
        false,
        true,
        "always { eventually { if N >= 0 { C && M } else { False } } }",
    ),
    (
        "idle",
        false,
        false,
        "always { eventually { C && N' == N } }",
    ),
    (
        "keeps",
        false,
        true,
        "always { eventually { C && N' >= N } }",
    ),
    (
        "grows",
        true,
        false,
        "eventually { always { S || N' > N } }",
    ),
    (
        "nots",
        true,
        false,
        "eventually { always { !(C && N' < N) } }",
    ),
];

pub(super) fn cell(properties: &str, step: bool) -> String {
    let step = if step { "\nstep { go }\n" } else { "" };
    format!(
        "pub state n: Int

init {{ n = 0 }}

pub action go {{
  next {{ n' = 1 - n }}
}}

{properties}{step}"
    )
}

fn checks(instance: &str) -> String {
    let names = ["moved", "up"]
        .into_iter()
        .chain(TABLE.iter().map(|row| row.0))
        .map(|name| format!("{instance}.{name}"))
        .collect::<Vec<_>>();
    format!("  check {}\n", names.join(", "))
}

const PLAIN: &str = "use cell

inst a = cell()

inst b = cell()

step { b.go }

spec main {
  fair b.go
}
";

const INDEXED: &str = "use cell

inst cs[i in 0..1] = cell()

step { cs[1].go }

spec main {
  fair cs[i].go
}
";

fn mapped() -> String {
    format!(
        "use cell

state x: Int

state y: Int

init {{
  x = 0
  y = 0
}}

action flip {{
  next {{ y' = 1 - y }}
}}

inst a = cell() maps {{ n = x }}

inst b = cell() maps {{ n = y }}

step {{ flip }}

spec main {{
  fair flip
{}{}}}
",
        checks("a"),
        checks("b")
    )
}

fn mapped_indexed() -> String {
    format!(
        "use cell

state xs[0..1]: Int

init {{ xs |-> 0 }}

action flip(i: Int) {{
  require i == 1
  next {{ xs'[i] = 1 - xs[i] }}
}}

inst cs[i in 0..1] = cell() maps {{ n = xs[i] }}

step {{
  choose i in 0..1 {{ flip(i) }}
}}

spec main {{
  fair flip
{}}}
",
        checks("cs")
    )
}

fn hand() -> String {
    let mut properties = String::new();
    for (name, _, _, formula) in TABLE {
        for index in 0..2 {
            let state = format!("n{index}");
            let formula = formula
                .replace('C', "N' != N")
                .replace('S', "N' == N")
                .replace('M', "N' != N")
                .replace('U', "N' > N")
                .replace('N', &state);
            properties.push_str(&format!("temporal {name}{index} {{ {formula} }}\n\n"));
        }
    }
    format!(
        "state n0: Int

state n1: Int

init {{
  n0 = 0
  n1 = 0
}}

action go {{
  next {{ n1' = 1 - n1 }}
}}

step {{ go }}

{properties}spec main {{
  fair go
}}
"
    )
}

pub(super) fn talia(
    name: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
) -> std::process::Output {
    let folder = crate::support::test_folder("temporal_reads").join(name);
    std::fs::create_dir_all(&folder).unwrap();
    for (file, text) in files {
        std::fs::write(folder.join(file), text).unwrap();
        let format = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["fmt", "--check"])
            .arg(folder.join(file))
            .output()
            .unwrap();
        assert!(format.status.success(), "{name}/{file}: {format:?}");
    }
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(arguments)
        .output()
        .unwrap()
}

pub(super) fn json_report(
    name: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
) -> serde_json::Value {
    let output = talia(
        name,
        files,
        &[arguments, &["--json", "--timeout", "120"]].concat(),
    );
    serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "{name}: {e}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

pub(super) fn run(
    name: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
) -> BTreeMap<String, String> {
    let report = json_report(name, files, arguments);
    verdicts(&report)
}

fn verdicts(report: &serde_json::Value) -> BTreeMap<String, String> {
    report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"))
        .iter()
        .filter(|job| job["property"] != "<structural>")
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

pub(super) fn error(name: &str, files: &[(&str, &str)]) -> String {
    let output = talia(name, files, &[]);
    assert!(!output.status.success(), "{name}: {output:?}");
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn rows(holds: &str) -> Vec<(&'static str, String, String)> {
    let verdict = |ok: bool| if ok { holds } else { "Counterexample" }.to_string();
    [("moved", true, true), ("up", true, false)]
        .into_iter()
        .chain(TABLE.iter().map(|row| (row.0, row.1, row.2)))
        .map(|(name, idle, moving)| (name, verdict(idle), verdict(moving)))
        .collect()
}

pub(super) fn assert_forms(arguments: &[&str], holds: &str) {
    let engine = arguments[1];
    let plain_cell = cell(PROPERTIES, false);
    let mapped_cell = cell(PROPERTIES, true);
    let mut wrong = Vec::new();
    let mut expect = |model: &str, jobs: &BTreeMap<String, String>, key: String, want: &str| {
        if jobs.get(&key).map(String::as_str) != Some(want) {
            wrong.push(format!("{model}: {key} is not {want}: {jobs:?}"));
        }
    };
    let hand = run(
        &format!("{engine}-hand"),
        &[("main.tal", &hand())],
        arguments,
    );
    let two = [
        ("plain", PLAIN.to_string(), &plain_cell),
        ("mapped", mapped(), &mapped_cell),
    ];
    let one = [
        ("indexed", INDEXED.to_string(), &plain_cell),
        ("mapped-indexed", mapped_indexed(), &mapped_cell),
    ];
    for (model, entry, cell) in &two {
        let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
        let jobs = run(&format!("{engine}-{model}"), &files, arguments);
        for (name, idle, moving) in rows(holds) {
            expect(model, &jobs, format!("a.{name}"), &idle);
            expect(model, &jobs, format!("b.{name}"), &moving);
        }
    }
    for (model, entry, cell) in &one {
        let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
        let report = json_report(&format!("{engine}-{model}"), &files, arguments);
        let jobs = verdicts(&report);
        for (name, idle, moving) in rows(holds) {
            if engine == "symbolic" && name == "idle" {
                let mut idle_jobs = report["jobs"].as_array().unwrap().iter().filter(|job| {
                    let name = job["property"].as_str().unwrap();
                    (name.starts_with("cs[") || name == "cs.idle") && name.ends_with(".idle")
                });
                let failure = idle_jobs
                    .next()
                    .unwrap_or_else(|| panic!("{model}: {report}"));
                assert!(idle_jobs.next().is_none(), "{model}: {report}");
                assert!(
                    matches!(
                        failure["property"].as_str(),
                        Some("cs[0].idle" | "cs[1].idle")
                    ),
                    "{model}: {report}"
                );
                assert_eq!(failure["actual"], "Counterexample", "{model}: {report}");
                assert!(failure["trace"]["steps"].is_array(), "{model}: {report}");
                assert_eq!(failure["replay"]["checked"], true, "{model}: {report}");
                continue;
            }
            let key = match (idle == holds, moving == holds) {
                (true, true) => format!("cs.{name}"),
                (false, _) => format!("cs[0].{name}"),
                (true, false) => format!("cs[1].{name}"),
            };
            let want = if idle == holds { &moving } else { &idle };
            expect(model, &jobs, key, want);
        }
    }
    for (name, idle, moving) in rows(holds).into_iter().skip(2) {
        expect("hand", &hand, format!("{name}0"), &idle);
        expect("hand", &hand, format!("{name}1"), &moving);
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

const STEPS: &str = "invariant moved { n' != n }

invariant up { n' > n }
";

const OUTER: &str = "use cell

inst c = cell()

pub action go { c.go }

temporal inner { always { eventually { c.moved } } }
";

const ENTRY: &str = "use cell
use outer

inst a = cell()

inst b = cell()

inst cs[i in 0..1] = cell()

inst o = outer()

inst p = outer()

inst os[i in 0..1] = outer()

step {
  choose {
    b.go
    cs[1].go
    p.go
    os[1].go
  }
}

invariant a_not { !a.moved }

invariant b_not { !b.moved }

invariant zero_not { !cs[0].moved }

invariant qa { a.moved }

invariant qb { b.moved }

invariant ra { qa }

invariant rb { qb }

invariant both { a.moved && b.moved }

invariant either { a.moved || b.moved }

temporal ta { always { eventually { qa } } }

temporal tb { always { eventually { qb } } }

temporal tra { always { eventually { ra } } }

temporal trb { always { eventually { rb } } }

temporal t_both { always { eventually { both } } }

temporal t_either { always { eventually { either } } }

temporal sa { eventually { always { !qa } } }

temporal sb { eventually { always { !qb } } }

temporal a_often { always { eventually { a.moved } } }

temporal b_often { always { eventually { b.moved } } }

temporal a_still { eventually { always { !a.moved } } }

temporal b_still { eventually { always { !b.moved } } }

temporal a_rises { eventually { always { a.up } } }

temporal b_rises { eventually { always { b.up } } }

temporal a_back { always { eventually { a.n >= 0 => a.moved } } }

temporal b_back { always { eventually { b.n >= 0 => b.moved } } }

temporal each { all i in 0..1 { always { eventually { cs[i].moved } } } }

temporal zero { always { eventually { cs[0].moved } } }

temporal one { always { eventually { cs[1].moved } } }

temporal zero_still { eventually { always { !cs[0].moved } } }

temporal one_still { eventually { always { !cs[1].moved } } }

temporal far { always { eventually { o.c.moved } } }

temporal near { always { eventually { p.c.moved } } }

temporal deep { all i in 0..1 { always { eventually { os[i].c.moved } } } }

temporal deep_one { always { eventually { os[1].c.moved } } }

spec main {
  fair b.go
  fair cs[i].go
  fair p.go
  fair os[i].go
}
";

const MAPPED_ENTRY: &str = "use cell

state x: Int

state y: Int

state xs[0..1]: Int

init {
  x  = 0
  y  = 0
  xs |-> 0
}

action flip {
  next { y' = 1 - y }
}

action turn(i: Int) {
  require i == 1
  next { xs'[i] = 1 - xs[i] }
}

inst a = cell() maps { n = x }

inst b = cell() maps { n = y }

inst cs[i in 0..1] = cell() maps { n = xs[i] }

step {
  choose {
    flip
    choose i in 0..1 { turn(i) }
  }
}

temporal a_often { always { eventually { a.moved } } }

temporal b_often { always { eventually { b.moved } } }

temporal a_still { eventually { always { !a.moved } } }

temporal b_still { eventually { always { !b.moved } } }

temporal each { all i in 0..1 { always { eventually { cs[i].moved } } } }

temporal zero { always { eventually { cs[0].moved } } }

temporal one { always { eventually { cs[1].moved } } }

spec main {
  fair flip
  fair turn
}
";

pub(super) fn assert_entry_reads(arguments: &[&str], holds: &str) {
    let engine = arguments[1];
    let fails = "Counterexample";
    let mut wrong = Vec::new();
    let jobs = run(
        &format!("{engine}-entry"),
        &[
            ("main.tal", ENTRY),
            ("outer.tal", OUTER),
            ("cell.tal", &cell(STEPS, false)),
        ],
        arguments,
    );
    let expected = [
        ("a_not", holds),
        ("b_not", fails),
        ("zero_not", holds),
        ("qa", holds),
        ("qb", holds),
        ("ra", holds),
        ("both", holds),
        ("either", holds),
        ("ta", fails),
        ("tb", holds),
        ("tra", fails),
        ("trb", holds),
        ("t_both", fails),
        ("t_either", holds),
        ("sa", holds),
        ("sb", fails),
        ("a_often", fails),
        ("b_often", holds),
        ("a_still", holds),
        ("b_still", fails),
        ("a_rises", holds),
        ("b_rises", fails),
        ("a_back", fails),
        ("b_back", holds),
        ("each", fails),
        ("zero", fails),
        ("one", holds),
        ("zero_still", holds),
        ("one_still", fails),
        ("far", fails),
        ("near", holds),
        ("deep", fails),
        ("deep_one", holds),
        ("o.inner", fails),
        ("p.inner", holds),
        ("os[0].inner", fails),
        ("a.moved", holds),
        ("b.moved", holds),
        ("a.up", holds),
        ("b.up", fails),
        ("cs.moved", holds),
        ("cs[1].up", fails),
        ("o.c.moved", holds),
        ("p.c.up", fails),
    ];
    for (property, want) in expected {
        if jobs.get(property).map(String::as_str) != Some(want) {
            wrong.push(format!("entry: {property} is not {want}: {jobs:?}"));
        }
    }
    let jobs = run(
        &format!("{engine}-mapped-entry"),
        &[("main.tal", MAPPED_ENTRY), ("cell.tal", &cell(STEPS, true))],
        arguments,
    );
    let expected = [
        ("a_often", fails),
        ("b_often", holds),
        ("a_still", holds),
        ("b_still", fails),
        ("each", fails),
        ("zero", fails),
        ("one", holds),
    ];
    for (property, want) in expected {
        if jobs.get(property).map(String::as_str) != Some(want) {
            wrong.push(format!("mapped entry: {property} is not {want}: {jobs:?}"));
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

const NATIVE: [&str; 4] = ["--engine", "native", "--workers", "2"];

const TLC: [&str; 6] = [
    "--engine",
    "tlc",
    "--workers",
    "2",
    "--memory-limit",
    "2667",
];

const Z3: [&str; 4] = ["--engine", "symbolic", "--length", "4"];

const Z3_ENTRY: [&str; 4] = ["--engine", "symbolic", "--length", "8"];

#[test]
fn a_temporal_read_of_a_step_invariant_has_its_reading_on_native() {
    assert_forms(&NATIVE, "Holds");
}

#[test]
fn a_temporal_read_of_a_step_invariant_has_its_reading_on_z3() {
    let test = "a_temporal_read_of_a_step_invariant_has_its_reading_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_forms(&Z3, "BoundedHolds");
}

#[test]
fn an_entry_read_of_a_step_invariant_has_its_reading_on_native() {
    assert_entry_reads(&NATIVE, "Holds");
}

#[test]
fn an_entry_read_of_a_step_invariant_has_its_reading_on_z3() {
    let test = "an_entry_read_of_a_step_invariant_has_its_reading_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_entry_reads(&Z3_ENTRY, "BoundedHolds");
}

#[test]
fn a_temporal_read_with_no_reading_is_a_compile_error() {
    let message = "a step invariant cannot be read here";
    let cases = [
        (
            "condition",
            "temporal bad { always { eventually { if moved { True } else { False } } } }",
            message,
        ),
        (
            "argument",
            "temporal bad { always { eventually { (moved, 1) == (True, 1) } } }",
            message,
        ),
        (
            "every",
            "temporal bad { always { moved } }",
            "temporal properties read a step only in",
        ),
        (
            "bare",
            "temporal bad { moved }",
            "temporal properties read a step only in",
        ),
    ];
    for (name, property, message) in cases {
        let cell = cell(&format!("{STEPS}\n{property}\n"), false);
        let text = error(name, &[("main.tal", PLAIN), ("cell.tal", &cell)]);
        assert!(text.contains(message), "{name}: {text}");
    }
    let entry = PLAIN.replace(
        "spec main",
        "temporal bad { always { eventually { if a.moved { True } else { False } } } }\n\nspec main",
    );
    let text = error(
        "entry-condition",
        &[("main.tal", &entry), ("cell.tal", &cell(STEPS, false))],
    );
    assert!(text.contains(message), "entry: {text}");
}

mod tool_tlc {
    use super::*;

    #[test]
    fn an_entry_read_of_a_step_invariant_has_its_reading_on_tlc() {
        let test = "an_entry_read_of_a_step_invariant_has_its_reading_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_entry_reads(&TLC, "Holds");
    }

    #[test]
    fn a_temporal_read_of_a_step_invariant_has_its_reading_on_tlc() {
        let test = "a_temporal_read_of_a_step_invariant_has_its_reading_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_forms(&TLC, "Holds");
    }
}
