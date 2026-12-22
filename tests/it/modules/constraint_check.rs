use std::process::Command;

pub(super) const NATIVE: [&str; 4] = ["--engine", "native", "--workers", "1"];
const KIND: &str = "instance_constraint";

pub(super) fn cell(derived: &str, clauses: &str) -> String {
    format!(
        "pub state n: Int\n\ninit {{ n = 0 }}\n\n{derived}\n\npub action inc {{\n  require n < 5\n  next {{ n' = n + 1 }}\n}}\n\nstep {{ inc }}\n\ninvariant bounded {{ n <= 3 }}\n\nspec main {{\n{clauses}  allow Deadlock\n}}\n"
    )
}

pub(super) const SMALL: &str = "derived small = n < 3";

pub(super) fn entry(limit: u32) -> String {
    format!(
        "use cell\n\ninst a = cell()\n\naction go {{\n  require a.n < {limit}\n  a.inc\n}}\n\nstep {{ go }}\n\nspec main {{\n  allow Deadlock\n}}\n"
    )
}

pub(super) struct Run {
    pub(super) json: serde_json::Value,
    pub(super) code: Option<i32>,
}

pub(super) fn run(name: &str, files: &[(&str, &str)], arguments: &[&str]) -> Run {
    let folder = crate::support::test_folder("constraint_check").join(name);
    std::fs::create_dir_all(&folder).unwrap();
    for (file, text) in files {
        std::fs::write(folder.join(file), text).unwrap();
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    let json = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{name}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    Run {
        json,
        code: output.status.code(),
    }
}

pub(super) fn messages(run: &Run) -> Vec<String> {
    run.json["warnings"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|warning| warning["kind"] == KIND)
        .map(|warning| warning["message"].as_str().unwrap().to_string())
        .collect()
}

pub(super) fn jobs(run: &Run) -> Vec<(String, String, String)> {
    run.json["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{}", run.json))
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
                job["states"].to_string(),
            )
        })
        .collect()
}

fn case(
    name: &str,
    files: &[(&str, &str)],
    control: &str,
    arguments: &[&str],
    expected: &[String],
) {
    let result = run(name, files, arguments);
    let mut files = files.to_vec();
    files.retain(|(file, _)| *file != "cell.tal");
    files.push(("cell.tal", control));
    let twin = run(&format!("{name}-control"), &files, arguments);
    assert_eq!(messages(&result), expected, "{name}: {}", result.json);
    assert!(messages(&twin).is_empty(), "{name}: {}", twin.json);
    assert!(!jobs(&result).is_empty(), "{name}: {}", result.json);
    assert_eq!(jobs(&result), jobs(&twin), "{name}");
    assert_eq!(result.code, twin.code, "{name}");
}

pub(super) fn text(reaches: &str, label: &str) -> String {
    format!(
        "{reaches} of cell.tal (spec main) excludes; a result of cell.tal alone under that constraint does not hold for {label} here"
    )
}

#[test]
fn an_instance_that_breaks_the_constraint_warns_with_the_trace() {
    let constrained = cell(SMALL, "  constraint small\n");
    let control = cell(SMALL, "");
    let expected = [text("a reaches a.n = 3, which the constraint small", "a")];
    let broken = entry(5);
    let files = [
        ("main.tal", broken.as_str()),
        ("cell.tal", constrained.as_str()),
    ];
    case("broken", &files, &control, &NATIVE, &expected);
    let result = run("broken", &files, &NATIVE);
    let warning = &result.json["warnings"][0];
    assert_eq!(warning["source"]["line"], 3, "{}", result.json);
    let steps = warning["trace"]["steps"].as_array().unwrap();
    assert_eq!(steps.len(), 4, "init and three steps: {}", result.json);
    let clean = entry(2);
    let files = [
        ("main.tal", clean.as_str()),
        ("cell.tal", constrained.as_str()),
    ];
    case("kept", &files, &control, &NATIVE, &[]);
    let folder = crate::support::test_folder("constraint_check").join("broken");
    let human = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(NATIVE)
        .output()
        .unwrap();
    let shown = String::from_utf8_lossy(&human.stdout);
    assert!(
        shown.contains(&format!("warning: {} (main.tal:3)\n  0 init", expected[0])),
        "{shown}"
    );
}

#[test]
fn an_action_constraint_is_tested_on_each_step_that_changes_the_instance() {
    let control = cell(SMALL, "");
    let constrained = cell(SMALL, "  action constraint n' <= 2\n");
    let broken = entry(5);
    let expected = [text(
        "a takes a step to a.n = 3 that the action constraint n' <= 2",
        "a",
    )];
    let files = [
        ("main.tal", broken.as_str()),
        ("cell.tal", constrained.as_str()),
    ];
    case("action", &files, &control, &NATIVE, &expected);
    let grows = cell(SMALL, "  action constraint n' > n\n");
    let main = "use cell\n\ninst a = cell()\n\nstate k: Int\n\ninit { k = 0 }\n\naction go {\n  require a.n < 2\n  a.inc\n}\n\naction tick {\n  require k < 2\n  next { k' = k + 1 }\n}\n\nstep {\n  choose {\n    go\n    tick\n  }\n}\n\nspec main {\n  allow Deadlock\n}\n";
    let files = [("main.tal", main), ("cell.tal", grows.as_str())];
    case("framed", &files, &control, &NATIVE, &[]);
}

#[test]
fn an_indexed_instance_names_the_index() {
    let constrained = cell(SMALL, "  constraint small\n");
    let control = cell(SMALL, "");
    let main = "use cell\n\ninst cs[i in 0..1] = cell()\n\naction go0 {\n  require cs[0].n < 2\n  cs[0].inc\n}\n\naction go1 {\n  require cs[1].n < 5\n  cs[1].inc\n}\n\nstep {\n  choose {\n    go0\n    go1\n  }\n}\n\nspec main {\n  allow Deadlock\n}\n";
    let expected = [text(
        "cs[1] reaches cs.n[1] = 3, which the constraint small",
        "cs[1]",
    )];
    let files = [("main.tal", main), ("cell.tal", constrained.as_str())];
    case("indexed", &files, &control, &NATIVE, &expected);
}

#[test]
fn each_spec_is_tested_and_a_parameter_has_its_argument() {
    let two = format!(
        "{}\nspec wide {{\n  constraint roomy\n  allow Deadlock\n}}\n",
        cell(
            "derived small = n < 3\n\nderived roomy = n < 9",
            "  constraint small\n"
        )
    );
    let control = cell("derived small = n < 3\n\nderived roomy = n < 9", "");
    let broken = entry(5);
    let expected = [text("a reaches a.n = 3, which the constraint small", "a")];
    let files = [("main.tal", broken.as_str()), ("cell.tal", two.as_str())];
    case("two-specs", &files, &control, &NATIVE, &expected);
    let param = format!(
        "param cap: Int\n\n{}",
        cell("derived small = n < cap", "  constraint small\n")
    );
    let control = format!("param cap: Int\n\n{}", cell("derived small = n < cap", ""));
    let main = entry(5).replace("cell()", "cell(cap = 2)");
    let expected = [text("a reaches a.n = 2, which the constraint small", "a")];
    let files = [("main.tal", main.as_str()), ("cell.tal", param.as_str())];
    case("param", &files, &control, &NATIVE, &expected);
}

#[test]
fn an_error_of_the_constraint_is_a_break_and_no_error_of_the_search() {
    let derived = "derived small = 6 // (3 - n) > 1";
    let constrained = cell(derived, "  constraint small\n");
    let control = cell(derived, "");
    let broken = entry(5);
    let expected = ["a reaches a.n = 3, which the constraint small of cell.tal (spec main) excludes (it has no value there: division requires a positive divisor); a result of cell.tal alone under that constraint does not hold for a here".to_string()];
    let files = [
        ("main.tal", broken.as_str()),
        ("cell.tal", constrained.as_str()),
    ];
    case("error", &files, &control, &NATIVE, &expected);
}

#[test]
fn a_nested_instance_and_a_reduced_search_keep_their_counts() {
    let constrained = cell(SMALL, "  constraint small\n");
    let control = cell(SMALL, "");
    let outer = "use cell\n\ninst c = cell()\n\npub action go {\n  require c.n < 5\n  c.inc\n}\n";
    let main =
        "use outer\n\ninst o = outer()\n\nstep { o.go }\n\nspec main {\n  allow Deadlock\n}\n";
    let files = [
        ("main.tal", main),
        ("outer.tal", outer),
        ("cell.tal", constrained.as_str()),
    ];
    let expected = [text(
        "o.c reaches o.c.n = 3, which the constraint small",
        "o.c",
    )];
    case("nested", &files, &control, &NATIVE, &expected);
    let expected = [text("a reaches a.n = 3, which the constraint small", "a")];
    let view = entry(5).replace(
        "spec main {\n  allow Deadlock\n}",
        "derived seen = a.n\n\nspec main {\n  allow Deadlock\n  view seen\n}",
    );
    let files = [
        ("main.tal", view.as_str()),
        ("cell.tal", constrained.as_str()),
    ];
    case("view", &files, &control, &NATIVE, &expected);
    let symmetric = entry(5)
        .replace(
            "inst a = cell()",
            "type Worker {\n  W1\n  W2\n}\n\nconst workers = Worker\n\nstate w: Worker\n\ninit {\n  choose v in workers { w = v }\n}\n\ninst a = cell()",
        )
        .replace("  allow Deadlock\n}", "  symmetric workers\n  allow Deadlock\n}");
    let files = [
        ("main.tal", symmetric.as_str()),
        ("cell.tal", constrained.as_str()),
    ];
    let warning = text("a reaches a.n = 3, which the constraint small", "a");
    case("symmetric", &files, &control, &NATIVE, &[warning]);
}

#[test]
fn a_stopped_search_has_no_checked_warning() {
    let constrained = cell(SMALL, "  constraint small\n");
    let control = cell(SMALL, "");
    let broken = entry(5);
    let files = [
        ("main.tal", broken.as_str()),
        ("cell.tal", constrained.as_str()),
    ];
    let first = [NATIVE.as_slice(), &["--stop-at-first"]].concat();
    case("stop-at-first", &files, &control, &first, &[]);
    let bounded = [NATIVE.as_slice(), &["--max-states", "2"]].concat();
    case("max-states", &files, &control, &bounded, &[]);
}
