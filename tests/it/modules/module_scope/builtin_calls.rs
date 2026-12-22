use super::*;
use crate::support;

struct Name {
    name: &'static str,
    function: &'static str,
    built_in: &'static str,
    authored: &'static str,
}

const NAMES: [Name; 8] = [
    Name {
        name: "max",
        function: "fn max(a: Int, b: Int) -> Int { a }",
        built_in: "max(1, 2) == 2",
        authored: "max(1, 2) == 1",
    },
    Name {
        name: "min",
        function: "fn min(a: Int, b: Int) -> Int { b }",
        built_in: "min(1, 2) == 1",
        authored: "min(1, 2) == 2",
    },
    Name {
        name: "max_set",
        function: "fn max(xs: Set(Int)) -> Int { 0 }",
        built_in: "max({1, 3}) == 3",
        authored: "max({1, 3}) == 0",
    },
    Name {
        name: "size",
        function: "fn size(xs: Set(Int)) -> Int { 7 }",
        built_in: "size({1, 2}) == 2",
        authored: "size({1, 2}) == 7",
    },
    Name {
        name: "map",
        function: "fn map(xs: Set(Int), f: fn(Int) -> Int) -> Set(Int) { xs }",
        built_in: "map({1, 2}, fn(x) { x + 1 }) == {2, 3}",
        authored: "map({1, 2}, fn(x) { x + 1 }) == {1, 2}",
    },
    Name {
        name: "length",
        function: "fn length(xs: List(Int)) -> Int { 0 }",
        built_in: "length([7, 8]) == 2",
        authored: "length([7, 8]) == 0",
    },
    Name {
        name: "contains",
        function: "fn contains(xs: Set(Int), x: Int) -> Bool { False }",
        built_in: "contains({1}, 1)",
        authored: "!contains({1}, 1)",
    },
    Name {
        name: "insert",
        function: "fn insert(xs: Set(Int), x: Int) -> Set(Int) { xs }",
        built_in: "insert({1}, 2) == {1, 2}",
        authored: "insert({1}, 2) == {1}",
    },
];

fn built_in_files(form: &str, name: &Name, reverse: bool) -> Vec<(String, String)> {
    let (module_call, entry_call) = if reverse {
        (name.authored, name.built_in)
    } else {
        (name.built_in, name.authored)
    };
    let (module_function, entry_function) = if reverse {
        (format!("{}\n\n", name.function), String::new())
    } else {
        (String::new(), format!("{}\n\n", name.function))
    };
    let init = if form == "used" {
        ""
    } else {
        "init { n = 0 }\n\n"
    };
    let step = if form == "mapped" {
        "\nstep {\n  choose {\n    go\n    next {}\n  }\n}\n\nspec main {}\n"
    } else {
        ""
    };
    let cell = format!(
        "pub state n: Int\n\n{init}{module_function}pub action go {{\n  require n == 0 && {module_call}\n  next {{ n' = 1 }}\n}}\n{step}"
    );
    let (load, instance, call, stays) = match form {
        "plain" => ("use cell", "inst a = cell()", "a.go", "a.n"),
        "indexed" => (
            "use cell",
            "inst cs[i in 0..1] = cell()",
            "choose i in 0..1 { cs[i].go }",
            "cs[0].n + cs[1].n",
        ),
        "mapped" => (
            "use cell",
            "state cn: Int\n\ninit { cn = 0 }\n\naction two {\n  require cn == 0\n  next { cn' = 1 }\n}\n\ninst c = cell() maps { n = cn }",
            "two",
            "",
        ),
        "nested" => ("use outer", "inst a = outer()", "a.go2", "a.b.n"),
        _ => ("use cell *", "init { n = 0 }", "go", "n"),
    };
    let (stays, spec) = if form == "mapped" {
        (String::new(), "spec main { refines c }\n")
    } else {
        (
            format!("invariant stays {{ {stays} == 0 }}\n\n"),
            "spec main {}\n",
        )
    };
    let main = format!(
        "{load}\n\n{entry_function}{instance}\n\nstep {{\n  choose {{\n    {call}\n    next {{}}\n  }}\n}}\n\n{stays}invariant own {{ {entry_call} }}\n\n{spec}"
    );
    let mut files = vec![
        ("main.tal".to_string(), main),
        ("cell.tal".to_string(), cell),
    ];
    if form == "nested" {
        files.push((
            "outer.tal".to_string(),
            "use cell\n\ninst b = cell()\n\npub action go2 { b.go }\n".to_string(),
        ));
    }
    files
}

fn built_in_models(names: &[&str]) -> Vec<(String, Vec<(String, String)>)> {
    let mut models = Vec::new();
    for name in NAMES.iter().filter(|name| names.contains(&name.name)) {
        for form in FORMS {
            for reverse in [false, true] {
                if !(form == "used" && reverse) {
                    let label =
                        format!("{}-{form}{}", name.name, if reverse { "-rev" } else { "" });
                    models.push((label, built_in_files(form, name, reverse)));
                }
            }
        }
    }
    models
}

const ALL: [&str; 8] = [
    "max", "min", "max_set", "size", "map", "length", "contains", "insert",
];

#[test]
fn a_bare_built_in_call_in_a_module_compiles_in_every_form_when_the_entry_declares_the_name() {
    let mut wrong = Vec::new();
    for (label, files) in built_in_models(&ALL) {
        let result = compiled(&files);
        if result != "compiles" {
            wrong.push(format!("{label}: {result}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn verdicts(label: &str, files: &[(String, String)], arguments: &[&str]) -> Vec<(String, String)> {
    let folder = crate::support::test_folder("module_scope_builtin_calls").join(label);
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
    let mut results = report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{label}: {report}"))
        .iter()
        .filter(|job| job["property"] != "<structural>")
        .map(|job| {
            (
                job["property"].as_str().unwrap_or_default().to_string(),
                job["actual"].as_str().unwrap_or_default().to_string(),
            )
        })
        .collect::<Vec<_>>();
    results.sort();
    results
}

pub(super) fn assert_built_in_calls(names: &[&str], arguments: &[&str], holds: &str) {
    let mut wrong = Vec::new();
    for (label, files) in built_in_models(names) {
        let expected = if label.contains("-mapped") {
            vec![("c", holds), ("own", holds)]
        } else {
            vec![("own", holds), ("stays", "Counterexample")]
        }
        .into_iter()
        .map(|(property, result)| (property.to_string(), result.to_string()))
        .collect::<Vec<_>>();
        let actual = verdicts(&label, &files, arguments);
        if actual != expected {
            wrong.push(format!("{label}: {actual:?}"));
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}\n{}", wrong.join("\n"));
}

#[test]
fn a_module_calls_the_built_in_and_the_entry_its_fn_on_native() {
    assert_built_in_calls(&ALL, &["--engine", "native", "--workers", "2"], "Holds");
}

#[test]
fn a_module_calls_the_built_in_and_the_entry_its_fn_on_z3() {
    let test = "a_module_calls_the_built_in_and_the_entry_its_fn_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_built_in_calls(
        &["max", "size", "map"],
        &["--engine", "symbolic", "--length", "2"],
        "BoundedHolds",
    );
}

#[test]
fn a_hidden_name_that_is_not_a_called_fn_keeps_its_error() {
    let size = &NAMES[3];
    let with = |function: &str, call: &str| {
        let mut files = built_in_files("plain", size, false);
        files[0].1 = files[0].1.replace(size.function, function);
        files[1].1 = files[1].1.replace(size.built_in, call);
        files
    };
    let cases = [
        (
            with("const max = 3", "max(1, 2) == 2"),
            "main.tal:3:1: builtin name cannot be redeclared: max",
        ),
        (
            with(size.function, "size == size"),
            "cell.tal:6:21: unknown name size",
        ),
    ];
    for (files, expected) in cases {
        let result = compiled(&files);
        assert!(result.starts_with(expected), "{expected}: {result}");
    }
    let mut files = with("state size: Int\n\ninit { size = 7 }", size.built_in);
    files[0].1 = files[0].1.replace(size.authored, "size == 7");
    assert_eq!(
        verdicts("state", &files, &["--engine", "native", "--workers", "2"]),
        [("own", "Holds"), ("stays", "Counterexample")]
            .map(|(property, result)| (property.to_string(), result.to_string()))
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_module_calls_the_built_in_and_the_entry_its_fn_on_tlc() {
        let test = "a_module_calls_the_built_in_and_the_entry_its_fn_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_built_in_calls(
            &["max", "size", "map"],
            &[
                "--engine",
                "tlc",
                "--workers",
                "2",
                "--memory-limit",
                "3000",
            ],
            "Holds",
        );
    }
}
