use crate::support;
use std::{collections::BTreeMap, process::Command};
use talia::{check, modules};

struct Name {
    name: &'static str,
    function: &'static str,
    authored: &'static str,
    built_in: &'static str,
}

const NAMES: [Name; 6] = [
    Name {
        name: "max",
        function: "fn max(a: Int, b: Int) -> Int { a + b }",
        authored: "max(t + 1, 2) == 3",
        built_in: "max(t + 1, 2) == 2",
    },
    Name {
        name: "min",
        function: "fn min(a: Int, b: Int) -> Int { a + b }",
        authored: "min(t + 1, 2) == 3",
        built_in: "min(t + 1, 2) == 1",
    },
    Name {
        name: "size",
        function: "fn size(xs: Set(Int)) -> Int { 7 }",
        authored: "size({t, 1}) == 7",
        built_in: "size({t, 1}) == 2",
    },
    Name {
        name: "length",
        function: "fn length(xs: List(Int)) -> Int { 0 }",
        authored: "length([t, 8]) == 0",
        built_in: "length([t, 8]) == 2",
    },
    Name {
        name: "insert",
        function: "fn insert(xs: Set(Int), x: Int) -> Set(Int) { xs }",
        authored: "insert({t}, 2) == {0}",
        built_in: "insert({t}, 2) == {0, 2}",
    },
    Name {
        name: "map",
        function: "fn map(xs: Set(Int), f: fn(Int) -> Int) -> Set(Int) { xs }",
        authored: "map({t, 1}, fn(x) { x + 1 }) == {0, 1}",
        built_in: "map({t, 1}, fn(x) { x + 1 }) == {1, 2}",
    },
];

const PLACES: [&str; 3] = ["entry", "used", "inst"];

const FN_RUNS: [&str; 3] = ["named", "qualified", "own"];

const BUILT_IN_NAMES: [&str; 41] = [
    "range",
    "div",
    "mod",
    "pow",
    "abs",
    "contains",
    "is_empty",
    "insert",
    "union",
    "intersect",
    "difference",
    "is_subset",
    "subsets",
    "remove",
    "filter",
    "map",
    "append",
    "concat",
    "first",
    "rest",
    "length",
    "is_prefix",
    "is_strict_prefix",
    "remove_at",
    "remove_all",
    "to_set",
    "index_of",
    "rotate",
    "rotations",
    "lex_leq",
    "longest_common_prefix",
    "permutations",
    "bounded",
    "from_keys",
    "to_list",
    "unwrap_or",
    "has_value",
    "max",
    "min",
    "keys",
    "size",
];

const OTHER: &str = "pub fn other(k: Int) -> Int { k }\n";

fn files(place: &str, load: &str, name: &Name) -> Vec<(String, String)> {
    let (mut authored, mut built_in) = (name.authored.to_string(), name.built_in.to_string());
    if load == "qualified" {
        let bare = format!("{}(", name.name);
        let qualified = format!("cell.{}(", name.name);
        authored = authored.replace(&bare, &qualified);
        built_in = built_in.replace(&bare, &qualified);
    }
    let (line, own, cell) = match load {
        "named" => (
            format!("use cell {{ {} }}", name.name),
            String::new(),
            format!("pub {}\n", name.function),
        ),
        "own" => (
            "use cell *".to_string(),
            format!("{}\n\n", name.function),
            OTHER.to_string(),
        ),
        "absent" => ("use cell *".to_string(), String::new(), OTHER.to_string()),
        _ => (
            "use cell *".to_string(),
            String::new(),
            format!("{OTHER}\npub {}\n", name.function),
        ),
    };
    let state =
        "state t: Int\n\ninit { t = 0 }\n\naction go {\n  require t == 0\n  next { t' = 0 }\n}\n";
    let step = |call: &str| format!("step {{\n  choose {{\n    {call}\n    next {{}}\n  }}\n}}\n");
    let (main, mid) = match place {
        "entry" => (
            format!(
                "{line}\n\n{own}{state}\n{}\ninvariant fn_ran {{ {authored} }}\n\ninvariant built_in_ran {{ {built_in} }}\n\nspec main {{}}\n",
                step("go")
            ),
            None,
        ),
        "used" => (
            format!(
                "use mid *\n\n{state}\n{}\ninvariant fn_ran {{ call_fn(t) }}\n\ninvariant built_in_ran {{ call_built_in(t) }}\n\nspec main {{}}\n",
                step("go")
            ),
            Some(format!(
                "{line}\n\n{own}pub fn call_fn(t: Int) -> Bool {{ {authored} }}\n\npub fn call_built_in(t: Int) -> Bool {{ {built_in} }}\n"
            )),
        ),
        _ => (
            format!(
                "use mid\n\ninst a = mid()\n\n{}\ninvariant fn_ran {{ a.call_fn }}\n\ninvariant built_in_ran {{ a.call_built_in }}\n\nspec main {{}}\n",
                step("a.go")
            ),
            Some(format!(
                "{line}\n\n{own}pub {state}\npub derived call_fn = {authored}\n\npub derived call_built_in = {built_in}\n"
            )
            .replace("\naction go", "\npub action go")),
        ),
    };
    let mut files = vec![
        ("main.tal".to_string(), main),
        ("cell.tal".to_string(), cell),
    ];
    if let Some(mid) = mid {
        files.push(("mid.tal".to_string(), mid));
    }
    files
}

fn compiled(files: &[(String, String)]) -> String {
    let provider =
        modules::FileMapProvider::new(files.iter().cloned().collect::<BTreeMap<_, _>>()).unwrap();
    match modules::load(&provider, "main.tal") {
        Err(error) => error.to_string(),
        Ok(project) => match check::check_with_names(project.declarations, project.names) {
            Err(error) => error.to_string(),
            Ok(_) => "compiles".into(),
        },
    }
}

fn ambiguous(
    files: &[(String, String)],
    file: &str,
    label: &str,
    name: &str,
    cell: &str,
) -> String {
    let text = &files.iter().find(|(key, _)| key == file).unwrap().1;
    let (line, column) = text
        .lines()
        .enumerate()
        .find_map(|(line, content)| {
            let call = format!("{name}(");
            let column = content.find(&call)?;
            (!content.contains(&format!("fn {call}"))).then_some((line + 1, column + 1))
        })
        .unwrap();
    format!(
        "{label}:{line}:{column}: {name} is ambiguous here: the built-in {name}, or cell.{name} ({cell}); write cell.{name}(...)"
    )
}

fn error_labels(place: &str) -> (&'static str, &'static str, &'static str) {
    match place {
        "entry" => ("main.tal", "main.tal", "cell.tal:3:5"),
        "used" => ("mid.tal", "mid.tal", "cell.tal:3:5"),
        _ => (
            "mid.tal",
            "mid.tal[main.tal::a]",
            "cell.tal[main.tal::a]:3:5",
        ),
    }
}

#[test]
fn a_bare_call_of_a_built_in_name_under_a_star_import_is_an_error_at_the_call() {
    let mut wrong = Vec::new();
    for name in &NAMES {
        for place in PLACES {
            let files = files(place, "star", name);
            let (file, label, cell) = error_labels(place);
            let expected = ambiguous(&files, file, label, name.name, cell);
            let result = compiled(&files);
            if result != expected {
                wrong.push(format!(
                    "{} {place}: {result}\n  expected {expected}",
                    name.name
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_error_of_a_star_import_with_an_alias_names_the_alias() {
    let mut files = files("entry", "star", &NAMES[0]);
    files[0].1 = files[0].1.replace("use cell *", "use cell as c *");
    assert_eq!(
        compiled(&files),
        "main.tal:19:20: max is ambiguous here: the built-in max, or c.max (cell.tal:3:5); write c.max(...)"
    );
}

#[test]
fn the_hint_of_the_ambiguity_error_compiles() {
    for name in &NAMES {
        for place in PLACES {
            let mut files = files(place, "star", name);
            let (file, _, _) = error_labels(place);
            let error = compiled(&files);
            let hint = error
                .split_once("; write ")
                .map(|(_, hint)| hint.trim_end_matches("(...)").to_string())
                .unwrap_or_else(|| panic!("{} {place}: {error}", name.name));
            assert_eq!(hint, format!("cell.{}", name.name), "{error}");
            let text = &mut files.iter_mut().find(|(key, _)| key == file).unwrap().1;
            *text = text.replace(&format!(" {}(", name.name), &format!(" {hint}("));
            assert_eq!(compiled(&files), "compiles", "{} {place}", name.name);
        }
    }
}

#[test]
fn no_star_import_leaves_a_bare_call_to_the_built_in_in_silence() {
    let mut wrong = Vec::new();
    for name in BUILT_IN_NAMES {
        let cell = format!("pub fn {name}(a: Int) -> Int {{ a + 100 }}\n");
        let state = "state t: Int\n\ninit { t = 0 }\n\nstep { next {} }\n";
        let entry = vec![
            (
                "main.tal".to_string(),
                format!(
                    "use cell *\n\n{state}\ninvariant ran {{ {name}(t) == 100 }}\n\nspec main {{ allow Deadlock }}\n"
                ),
            ),
            ("cell.tal".to_string(), cell.clone()),
        ];
        let module = vec![
            (
                "main.tal".to_string(),
                format!(
                    "use mid *\n\n{state}\ninvariant ran {{ call(t) }}\n\nspec main {{ allow Deadlock }}\n"
                ),
            ),
            (
                "mid.tal".to_string(),
                format!("use cell *\n\npub fn call(t: Int) -> Bool {{ {name}(t) == 100 }}\n"),
            ),
            ("cell.tal".to_string(), cell),
        ];
        for (files, place) in [(entry, "main.tal:9:17"), (module, "mid.tal:3:31")] {
            let expected = format!(
                "{place}: {name} is ambiguous here: the built-in {name}, or cell.{name} (cell.tal:1:5)"
            );
            let result = compiled(&files);
            if !result.starts_with(&expected) {
                wrong.push(format!("{name} {place}: {result}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn verdicts(label: &str, files: &[(String, String)], arguments: &[&str]) -> (String, String) {
    let folder = crate::support::test_folder("star_names").join(label);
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
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{label}: {error}: {}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let result = |property: &str| {
        report["jobs"]
            .as_array()
            .unwrap_or_else(|| panic!("{label}: {report}"))
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("{label}: no job {property}: {report}"))["actual"]
            .as_str()
            .unwrap_or_default()
            .to_string()
    };
    (result("fn_ran"), result("built_in_ran"))
}

fn assert_which_ran(names: &[&str], arguments: &[&str], holds: &str) {
    let mut wrong = Vec::new();
    for name in NAMES.iter().filter(|name| names.contains(&name.name)) {
        for place in PLACES {
            for load in FN_RUNS.into_iter().chain(["absent"]) {
                let label = format!("{}-{place}-{load}-{}", name.name, arguments[1]);
                let expected = if load == "absent" {
                    ("Counterexample".to_string(), holds.to_string())
                } else {
                    (holds.to_string(), "Counterexample".to_string())
                };
                let actual = verdicts(&label, &files(place, load, name), arguments);
                if actual != expected {
                    wrong.push(format!("{label}: {actual:?}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}\n{}", wrong.join("\n"));
}

const ALL: [&str; 6] = ["max", "min", "size", "length", "insert", "map"];

#[test]
fn the_named_the_qualified_and_the_own_fn_run_and_an_absent_name_is_the_built_in_on_native() {
    assert_which_ran(&ALL, &["--engine", "native", "--workers", "2"], "Holds");
}

#[test]
fn the_named_the_qualified_and_the_own_fn_run_and_an_absent_name_is_the_built_in_on_z3() {
    let test =
        "the_named_the_qualified_and_the_own_fn_run_and_an_absent_name_is_the_built_in_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_which_ran(
        &["max", "size"],
        &["--engine", "symbolic", "--length", "2"],
        "BoundedHolds",
    );
}

#[test]
fn a_cell_that_gains_a_built_in_name_turns_the_bare_call_into_the_error() {
    let arguments = ["--engine", "native", "--workers", "2"];
    for name in &NAMES {
        for place in PLACES {
            let label = format!("{}-{place}-gain", name.name);
            let before = files(place, "absent", name);
            assert_eq!(
                verdicts(&label, &before, &arguments),
                ("Counterexample".to_string(), "Holds".to_string()),
                "{label}"
            );
            let after = files(place, "star", name);
            for (file, text) in &before {
                let gained = &after.iter().find(|(key, _)| key == file).unwrap().1;
                assert_eq!(file == "cell.tal", text != gained, "{label}: {file}");
            }
            let (file, shown, cell) = error_labels(place);
            assert_eq!(
                compiled(&after),
                ambiguous(&after, file, shown, name.name, cell),
                "{label}"
            );
        }
    }
}

#[test]
fn a_file_that_never_calls_the_name_bare_is_not_changed() {
    for name in &NAMES {
        let mut files = files("entry", "star", name);
        files[0].1 = files[0]
            .1
            .replace(name.authored, "other(t) == 0")
            .replace(name.built_in, "other(t) == 1");
        assert_eq!(
            verdicts(
                &format!("{}-quiet", name.name),
                &files,
                &["--engine", "native", "--workers", "2"]
            ),
            ("Holds".to_string(), "Counterexample".to_string()),
            "{}",
            name.name
        );
    }
    let cell = "pub state size: Int\n\npub fn length(xs: List(Int)) -> Int { 5 }\n\npub fn twice(f: fn(List(Int)) -> Int, xs: List(Int)) -> Int { f(xs) + f(xs) }\n\npub action rotate {\n  require size == 0\n  next { size' = 0 }\n}\n";
    let main = "use cell *\n\ninit { size = 0 }\n\nstep {\n  choose {\n    rotate\n    next {}\n  }\n}\n\ninvariant fn_ran { twice(length, [size]) == 10 }\n\ninvariant built_in_ran { twice(length, [size]) == 2 }\n\nspec main { fair rotate }\n";
    let files = vec![
        ("main.tal".to_string(), main.to_string()),
        ("cell.tal".to_string(), cell.to_string()),
    ];
    assert_eq!(
        verdicts(
            "uses-not-calls",
            &files,
            &["--engine", "native", "--workers", "2"]
        ),
        ("Holds".to_string(), "Counterexample".to_string())
    );
}

#[test]
fn a_bare_call_where_no_built_in_can_stand_is_the_declaration() {
    let cell =
        "pub state n: Int\n\npub action insert(x: Int) {\n  require n == 0\n  next { n' = x }\n}\n";
    let main = |call: &str| {
        format!(
            "use cell *\n\ninit {{ n = 0 }}\n\nstep {{\n  choose {{\n    {call}\n    next {{}}\n  }}\n}}\n\ninvariant small {{ n <= 1 }}\n\nspec main {{}}\n"
        )
    };
    let project = |call: &str| {
        vec![
            ("main.tal".to_string(), main(call)),
            ("cell.tal".to_string(), cell.to_string()),
        ]
    };
    let native = ["--engine", "native", "--workers", "2"];
    let mut results = Vec::new();
    for call in ["insert(2)", "cell.insert(2)"] {
        assert_eq!(compiled(&project(call)), "compiles", "{call}");
        results.push(small(
            &format!("step-{}", call.len()),
            &project(call),
            &native,
        ));
    }
    assert_eq!(results, ["Counterexample", "Counterexample"]);
    let mut fair = project("insert(2)");
    fair[0].1 = fair[0]
        .1
        .replace("spec main {}", "spec main { fair insert(2) }");
    assert_eq!(compiled(&fair), "compiles");
    let cell = "pub state n: Int\n\npub update insert(x: Int) {\n  n' = x\n}\n";
    let main = |fair: &str, call: &str| {
        format!(
            "use cell *\n\ninit {{ n = 0 }}\n\naction put {{\n  require n == 0\n  next {{ {call} }}\n}}\n\nstep {{\n  choose {{\n    put\n    next {{}}\n  }}\n}}\n\ninvariant small {{ n <= 1 }}\n\nspec main {{ {fair} }}\n"
        )
    };
    for (fair, call) in [
        ("", "insert(2)"),
        ("", "cell.insert(2)"),
        ("fair put", "insert(2)"),
    ] {
        let files = vec![
            ("main.tal".to_string(), main(fair, call)),
            ("cell.tal".to_string(), cell.to_string()),
        ];
        assert_eq!(compiled(&files), "compiles", "{fair} {call}");
        let label = format!("next-{}-{}", fair.len(), call.len());
        assert_eq!(small(&label, &files, &native), "Counterexample", "{call}");
    }
}

fn small(label: &str, files: &[(String, String)], arguments: &[&str]) -> String {
    let folder = crate::support::test_folder("star_names").join(label);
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
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{label}: {error}: {output:?}"));
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "small")
        .unwrap_or_else(|| panic!("{label}: {report}"))["actual"]
        .as_str()
        .unwrap()
        .to_string()
}

#[test]
fn two_files_that_bring_one_name_and_an_own_name_against_a_loaded_name_stay_errors() {
    let function = |body: &str| format!("pub fn max(a: Int, b: Int) -> Int {{ {body} }}\n");
    let tail = |call: &str| {
        format!(
            "state t: Int\n\ninit {{ t = 0 }}\n\nstep {{ next {{}} }}\n\ninvariant ok {{ {call} }}\n\nspec main {{ allow Deadlock }}\n"
        )
    };
    let project = |main: String| {
        vec![
            ("main.tal".to_string(), main),
            ("a.tal".to_string(), function("a + b")),
            ("b.tal".to_string(), function("a")),
        ]
    };
    for call in ["max(t, 1) == 1", "t == 0"] {
        let cases = [
            (
                format!("use a *\nuse b *\n\n{}", tail(call)),
                "main.tal:2:1: imported name max clashes with a.tal:1:5",
            ),
            (
                format!("use a {{ max }}\nuse b *\n\n{}", tail(call)),
                "main.tal:2:1: imported name max clashes with a.tal:1:5",
            ),
            (
                format!("use a *\nuse b {{ max }}\n\n{}", tail(call)),
                "main.tal:2:1: imported name max clashes with a.tal:1:5",
            ),
            (
                format!(
                    "use a *\n\nfn max(a: Int, b: Int) -> Int {{ b }}\n\n{}",
                    tail(call)
                ),
                "main.tal:1:1: imported name max clashes with main.tal:3:1",
            ),
        ];
        for (main, expected) in cases {
            assert_eq!(compiled(&project(main.clone())), expected, "{main}");
        }
    }
}

fn entry_output(files: &[(String, String)]) -> String {
    let provider =
        modules::FileMapProvider::new(files.iter().cloned().collect::<BTreeMap<_, _>>()).unwrap();
    let project = modules::load(&provider, "main.tal").unwrap();
    let own = project
        .declarations
        .iter()
        .filter(|declaration| declaration.span.file == "main.tal")
        .collect::<Vec<_>>();
    assert!(!own.is_empty());
    format!("{own:?}")
}

#[test]
fn a_file_that_does_not_load_the_changed_file_compiles_to_the_same_output() {
    let main = "use mid *\n\nstate t: Int\n\ninit { t = 0 }\n\nstep { next {} }\n\ninvariant fn_ran { max(t + 1, 2) == 3 && one(t) == 1 }\n\ninvariant built_in_ran { max(t + 1, 2) == 2 && one(t) == 1 }\n\nspec main { allow Deadlock }\n";
    let mid = "use lib *\n\npub fn one(k: Int) -> Int { base(k) + 1 }\n";
    let project = |lib: &str| {
        vec![
            ("main.tal".to_string(), main.to_string()),
            ("mid.tal".to_string(), mid.to_string()),
            ("lib.tal".to_string(), lib.to_string()),
        ]
    };
    let before = project("pub fn base(k: Int) -> Int { k }\n");
    let after = project(
        "pub fn base(k: Int) -> Int { k }\n\npub fn max(a: Int, b: Int) -> Int { a + b }\n",
    );
    assert_eq!(entry_output(&before), entry_output(&after));
    for (label, files) in [("ni-before", before), ("ni-after", after)] {
        assert_eq!(
            verdicts(label, &files, &["--engine", "native", "--workers", "2"]),
            ("Counterexample".to_string(), "Holds".to_string()),
            "{label}"
        );
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn the_named_the_qualified_and_the_own_fn_run_and_an_absent_name_is_the_built_in_on_tlc() {
        let test =
            "the_named_the_qualified_and_the_own_fn_run_and_an_absent_name_is_the_built_in_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_which_ran(
            &["max", "size"],
            &[
                "--engine",
                "tlc",
                "--workers",
                "2",
                "--memory-limit",
                "2667",
            ],
            "Holds",
        );
    }
}
