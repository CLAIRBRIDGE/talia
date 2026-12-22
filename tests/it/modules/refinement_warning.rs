use std::process::Command;

const KIND: &str = "refinement_constraint";

fn abstract_module(clauses: &str) -> String {
    format!(
        "pub state n: Int\n\ninit {{ n = 0 }}\n\nderived low = n <= 1\n\nderived wide = n <= 3\n\ninvariant inv {{ n >= 0 }}\n\npub action up {{\n  require n < 3\n  next {{ n' = n + 1 }}\n}}\n\nstep {{ up }}\n\nspec main {{\n  allow Deadlock\n{clauses}}}\n"
    )
}

const MAIN: &str = "use abs\n\nstate x: Int\n\ninit { x = 0 }\n\naction inc {\n  require x < 3\n  next { x' = x + 1 }\n}\n\ninst m = abs() maps { n = x }\n\nstep { inc }\n\nspec main {\n  allow Deadlock\n  refines m\n}\n";

const INDEXED: &str = "use abs\n\nstate xs[0..1]: Int\n\ninit { xs |-> 0 }\n\naction inc(i: Int) {\n  require xs[i] < 3\n  next { xs'[i] = xs[i] + 1 }\n}\n\ninst ms[i in 0..1] = abs() maps { n = xs[i] }\n\nstep { choose i in 0..1 { inc(i) } }\n\nspec main {\n  allow Deadlock\n  refines ms\n}\n";

struct Run {
    json: serde_json::Value,
    code: Option<i32>,
    text: String,
}

fn run(name: &str, main: &str, abs: &str, json: bool) -> Run {
    run_with(name, main, abs, json, &[])
}

fn run_with(name: &str, main: &str, abs: &str, json: bool, extra: &[&str]) -> Run {
    let folder = crate::support::test_folder("refinement_warning").join(name);
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("main.tal"), main).unwrap();
    std::fs::write(folder.join("abs.tal"), abs).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.arg("check").arg(folder.join("main.tal")).args([
        "--engine",
        "native",
        "--workers",
        "2",
        "--timeout",
        "120",
    ]);
    command.args(extra);
    if json {
        command.arg("--json");
    }
    let output = command.output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).to_string()
        + &String::from_utf8_lossy(&output.stderr);
    let json = if json {
        serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|error| panic!("{name}: {error}: {text}"))
    } else {
        serde_json::Value::Null
    };
    Run {
        json,
        code: output.status.code(),
        text,
    }
}

fn warnings(run: &Run) -> Vec<serde_json::Value> {
    run.json["warnings"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|warning| warning["kind"] == KIND)
        .cloned()
        .collect()
}

fn verdicts(run: &Run) -> Vec<(String, String)> {
    run.json["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{}", run.json))
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn text(clause: &str, name: &str) -> String {
    format!(
        "refines {name} is checked against abs without {clause} of spec main, and this run does not check that the mapped states keep it (a complete native search does); a property that holds for abs alone only under that constraint does not carry over"
    )
}

fn checked(reaches: &str, name: &str) -> String {
    format!(
        "{reaches} of abs.tal (spec main) excludes; a result of abs.tal alone under that constraint does not carry over through refines {name}"
    )
}

const LOW: &str = "m reaches m.n = 2, which the constraint low";

const STEP: &str = "m takes a step to m.n = 2 that the action constraint n' <= 1";

fn case(name: &str, main: &str, clauses: &str, expected: &[String]) {
    let result = run(name, main, &abstract_module(clauses), true);
    let control = run(&format!("{name}-control"), main, &abstract_module(""), true);
    let found = warnings(&result);
    let messages = found
        .iter()
        .map(|warning| warning["message"].as_str().unwrap().to_string())
        .collect::<Vec<_>>();
    assert_eq!(messages, expected, "{name}: {}", result.json);
    assert!(warnings(&control).is_empty(), "{name}: {}", control.json);
    assert!(!verdicts(&result).is_empty(), "{name}: {}", result.json);
    assert_eq!(verdicts(&result), verdicts(&control), "{name}");
    assert_eq!(result.code, control.code, "{name}");
}

#[test]
fn a_constraint_of_the_abstract_spec_warns_at_the_refines_line() {
    let expected = [checked(LOW, "m")];
    case("constraint", MAIN, "  constraint low\n", &expected);
    let result = run(
        "constraint-line",
        MAIN,
        &abstract_module("  constraint low\n"),
        true,
    );
    assert_eq!(
        warnings(&result)[0]["source"]["line"],
        18,
        "{}",
        result.json
    );
    let human = run(
        "constraint-human",
        MAIN,
        &abstract_module("  constraint low\n"),
        false,
    );
    assert!(
        human
            .text
            .contains(&format!("warning: {} (main.tal:18)", expected[0])),
        "{}",
        human.text
    );
}

#[test]
fn an_action_constraint_of_the_abstract_spec_warns() {
    let expected = [checked(STEP, "m")];
    case(
        "action-constraint",
        MAIN,
        "  action constraint n' <= 1\n",
        &expected,
    );
}

#[test]
fn both_clauses_are_one_warning() {
    let expected = [checked(LOW, "m")];
    case(
        "both",
        MAIN,
        "  constraint low\n  action constraint n' <= 1\n",
        &expected,
    );
    case(
        "state-broken",
        MAIN,
        "  constraint low\n  action constraint n' <= 3\n",
        &expected,
    );
    case(
        "step-broken",
        MAIN,
        "  constraint wide\n  action constraint n' <= 1\n",
        &[checked(STEP, "m")],
    );
}

#[test]
fn a_clause_that_changes_no_behavior_does_not_warn() {
    case("view", MAIN, "  view low\n", &[]);
    case("view-check", MAIN, "  view low\n  check inv\n", &[]);
    case("none", MAIN, "", &[]);
}

#[test]
fn an_indexed_instance_has_one_warning() {
    let expected = [checked(
        "ms[0] reaches ms[0].n = 2, which the constraint low",
        "ms",
    )];
    case("indexed", INDEXED, "  constraint low\n", &expected);
    case("indexed-clean", INDEXED, "", &[]);
}

#[test]
fn a_kept_constraint_does_not_warn_on_a_complete_search() {
    let abs = abstract_module("  constraint wide\n  action constraint n' <= 3\n");
    let result = run("kept", MAIN, &abs, true);
    assert!(warnings(&result).is_empty(), "{}", result.json);
    let stopped = run_with("kept-stopped", MAIN, &abs, true, &["--max-states", "2"]);
    let messages = warnings(&stopped)
        .iter()
        .map(|warning| warning["message"].as_str().unwrap().to_string())
        .collect::<Vec<_>>();
    let expected = [text("the constraint and the action constraint", "m")];
    assert_eq!(messages, expected, "{}", stopped.json);
    let first = run_with("kept-first", MAIN, &abs, true, &["--stop-at-first"]);
    assert_eq!(warnings(&first).len(), 1, "{}", first.json);
}

#[test]
fn the_checked_warning_has_its_trace() {
    let result = run("trace", MAIN, &abstract_module("  constraint low\n"), true);
    let found = warnings(&result);
    let steps = found[0]["trace"]["steps"]
        .as_array()
        .unwrap_or_else(|| panic!("{}", result.json));
    let actions = steps
        .iter()
        .map(|step| step["action"]["name"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(actions, ["init", "inc", "inc"], "{}", result.json);
}
