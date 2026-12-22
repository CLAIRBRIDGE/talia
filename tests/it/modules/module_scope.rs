use std::{collections::BTreeMap, path::PathBuf, process::Command};
use talia::{check, modules};

mod builtin_calls;
mod builtin_names;
mod target_names;
mod tool_tlc;
mod tool_z3;

const FIXTURES: &str = "tests/fixtures/modules/module_scope";

const FORMS: [&str; 5] = ["plain", "indexed", "mapped", "nested", "used"];

const ITEMS: [(&str, &str); 10] = [
    ("sw", "type Sw {\n  On\n  Off\n}\n"),
    ("pair", "type Pair {\n  Pair(a: Int, b: Int)\n}\n"),
    ("limit", "param limit: Int\n"),
    ("top", "const top = 3\n"),
    ("last", "state last: Sw\n"),
    ("high", "derived high = last == On\n"),
    ("twice", "fn twice(x: Int) -> Int { x * 2 }\n"),
    ("flip", "action flip_main {\n  next { last' = Off }\n}\n"),
    ("bump", "update bump() {\n  last' = On\n}\n"),
    ("ok", "invariant ok { top == 3 }\n"),
];

const GO: &str = "pub action go {\n  require n == 0\n  next { n' = 1 }\n}\n";

struct Kind {
    name: &'static str,
    body: &'static str,
    reads: &'static [&'static str],
    error: &'static str,
}

const KINDS: [Kind; 15] = [
    Kind {
        name: "constructor",
        body: "pub action go {\n  require Off != On\n  next { n' = 1 }\n}\n",
        reads: &["sw"],
        error: "6:11: unknown name Off",
    },
    Kind {
        name: "type",
        body: "@\npub fn no_sw(xs: Set(Sw)) -> Bool { xs == {} }\n",
        reads: &["sw"],
        error: "10:22: unsupported type Sw",
    },
    Kind {
        name: "record",
        body: "pub action go {\n  require Pair(a: 1, b: 2) == Pair(a: 1, b: 2)\n  next { n' = 1 }\n}\n",
        reads: &["pair"],
        error: "6:11: unknown record constructor Pair",
    },
    Kind {
        name: "fn",
        body: "pub action go {\n  require twice(1) == 2\n  next { n' = 1 }\n}\n",
        reads: &["twice"],
        error: "6:11: unknown name twice",
    },
    Kind {
        name: "const",
        body: "pub action go {\n  require top == 3\n  next { n' = 1 }\n}\n",
        reads: &["top"],
        error: "6:11: unknown name top",
    },
    Kind {
        name: "param",
        body: "pub action go {\n  require limit == 2\n  next { n' = 1 }\n}\n",
        reads: &["limit"],
        error: "6:11: unknown name limit",
    },
    Kind {
        name: "state",
        body: "pub action go {\n  require last == last\n  next { n' = 1 }\n}\n",
        reads: &["sw", "last"],
        error: "6:11: unknown name last",
    },
    Kind {
        name: "state_write",
        body: "pub action go {\n  require n == 0\n  next {\n    n' = 1\n    last' = Off\n  }\n}\n",
        reads: &["sw", "last"],
        error: "9:5: unknown state last",
    },
    Kind {
        name: "prime",
        body: "@\ninvariant moved { n' >= n || last' == last }\n",
        reads: &["sw", "last"],
        error: "10:30: unknown state last",
    },
    Kind {
        name: "derived",
        body: "pub action go {\n  require high || !high\n  next { n' = 1 }\n}\n",
        reads: &["sw", "last", "high"],
        error: "6:11: unknown name high",
    },
    Kind {
        name: "action",
        body: "pub action go { flip_main }\n",
        reads: &["sw", "last", "flip"],
        error: "5:17: flip_main is not an action",
    },
    Kind {
        name: "update",
        body: "pub action go {\n  require n == 0\n  next {\n    n' = 1\n    bump()\n  }\n}\n",
        reads: &["sw", "last", "bump"],
        error: "9:5: unknown update bump",
    },
    Kind {
        name: "property",
        body: "@\ninvariant both { ok && n >= 0 }\n",
        reads: &["top", "ok"],
        error: "10:18: unknown name ok",
    },
    Kind {
        name: "spec_check",
        body: "@\nspec mine { check ok }\n",
        reads: &["top", "ok"],
        error: "10:19: unknown property ok",
    },
    Kind {
        name: "fair",
        body: "@\nspec mine { fair flip_main }\n",
        reads: &["sw", "last", "flip"],
        error: "10:18: unknown name flip_main",
    },
];

fn has_state(kind: &Kind) -> bool {
    kind.reads.contains(&"last")
}

fn item(name: &str) -> &'static str {
    ITEMS.iter().find(|(key, _)| *key == name).unwrap().1
}

fn entry(form: &str, dropped: &[&str], bind: &str) -> String {
    let declarations = ITEMS
        .iter()
        .filter(|(name, _)| !dropped.contains(name))
        .map(|(_, text)| *text)
        .collect::<Vec<_>>()
        .join("\n");
    let init = match form {
        "used" => "init {\n  last = On\n  n = 0\n}\n",
        "mapped" => "init {\n  last = On\n  cn = 0\n}\n",
        _ => "init { last = On }\n",
    };
    let (load, instance, call) = match form {
        "plain" => ("use cell", format!("inst a = cell({bind})"), "a.go"),
        "indexed" => (
            "use cell",
            format!("inst cs[i in 0..1] = cell({bind})"),
            "choose i in 0..1 { cs[i].go }",
        ),
        "mapped" => (
            "use cell",
            format!(
                "state cn: Int\n\naction two {{\n  require cn == 0\n  next {{ cn' = 1 }}\n}}\n\ninst c = cell({bind}) maps {{ n = cn }}"
            ),
            "two",
        ),
        "nested" => ("use outer", "inst a = outer()".into(), "a.go2"),
        _ => ("use cell *", String::new(), "go"),
    };
    let spec = if form == "mapped" {
        "spec main {\n  refines c.main\n  run small\n}\n"
    } else {
        "spec main { run small }\n"
    };
    format!(
        "{load}\n\n{declarations}\n{init}\nscenario small {{ limit = 2 }}\n\n{instance}\n\nstep {{\n  choose {{\n    {call}\n    flip_main\n    next {{}}\n  }}\n}}\n\n{spec}"
    )
}

fn module(form: &str, kind: &Kind, declared: &[&str], loads: bool) -> String {
    let own = declared.iter().copied().map(item).collect::<String>();
    let header = match (form, declared.contains(&"last")) {
        ("used", _) => "pub state n: Int\n\n# main.tal sets n\n\n",
        (_, true) => "pub state n: Int\n\ninit {\n  n = 0\n  last = On\n}\n\n",
        _ => "pub state n: Int\n\ninit { n = 0 }\n\n",
    };
    let load = if loads { "use defs *\n\n" } else { "" };
    let footer = if form == "mapped" {
        "\nstep {\n  choose {\n    go\n    next {}\n  }\n}\n\nspec main {}\n"
    } else {
        ""
    };
    format!("{load}{header}{own}{}{footer}", kind.body.replace('@', GO))
}

fn project(form: &str, kind: &Kind, declared: &[&str], loads: bool) -> Vec<(String, String)> {
    let param = !loads && declared.contains(&"limit");
    let bind = if param && form != "nested" {
        "limit = top"
    } else {
        ""
    };
    let dropped = if form == "used" && !loads {
        declared
    } else {
        &[][..]
    };
    let in_module = if loads { &[][..] } else { declared };
    let mut files = vec![
        ("main.tal".to_string(), entry(form, dropped, bind)),
        ("cell.tal".to_string(), module(form, kind, in_module, loads)),
        (
            "outer.tal".to_string(),
            format!(
                "use cell\n\ninst b = cell({})\n\npub action go2 {{ b.go }}\n",
                if param { "limit = 2" } else { "" }
            ),
        ),
    ];
    if loads {
        let defs = declared
            .iter()
            .copied()
            .map(item)
            .collect::<Vec<_>>()
            .join("\n");
        files.push(("defs.tal".to_string(), defs));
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

#[test]
fn a_name_that_only_the_entry_declares_is_unknown_in_a_loaded_module_in_every_form() {
    let mut wrong = Vec::new();
    for form in FORMS {
        for kind in &KINDS {
            let expected = format!("cell.tal:{}", kind.error);
            let result = compiled(&project(form, kind, &[], false));
            if !result.starts_with(&expected) {
                wrong.push(format!("{form} {}: {result}", kind.name));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_module_that_declares_or_loads_the_name_compiles_in_every_form() {
    let mut wrong = Vec::new();
    for form in FORMS {
        for kind in &KINDS {
            if !(form == "mapped" && has_state(kind)) {
                let result = compiled(&project(form, kind, kind.reads, false));
                if result != "compiles" {
                    wrong.push(format!("{form} {} declared: {result}", kind.name));
                }
            }
            if !has_state(kind) && kind.name != "param" {
                let result = compiled(&project(form, kind, kind.reads, true));
                if result != "compiles" {
                    wrong.push(format!("{form} {} loaded: {result}", kind.name));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_module_does_not_see_the_names_of_the_instanced_module_that_loads_it() {
    let files = [
        ("main.tal", "use outer\n\ninst a = outer()\n\nstep {\n  choose {\n    a.go2\n    next {}\n  }\n}\n\nspec main {}\n"),
        ("outer.tal", "use cell\n\nconst only_outer = 7\n\ninst b = cell()\n\npub action go2 { b.go }\n"),
        ("cell.tal", "pub state n: Int\n\ninit { n = 0 }\n\npub action go {\n  require only_outer == 7\n  next { n' = 1 }\n}\n"),
    ]
    .map(|(name, text)| (name.to_string(), text.to_string()));
    let result = compiled(&files);
    assert!(
        result.starts_with("cell.tal[main.tal::a]:6:11: unknown name only_outer"),
        "{result}"
    );
}

fn wrong_projects() -> Vec<(String, PathBuf, String)> {
    let root = crate::support::test_folder("module_scope");
    let mut projects = Vec::new();
    for form in FORMS {
        for kind in &KINDS {
            let folder = root.join(format!("{form}-{}", kind.name));
            std::fs::create_dir_all(&folder).unwrap();
            for (name, text) in project(form, kind, &[], false) {
                std::fs::write(folder.join(name), text).unwrap();
            }
            let expected = format!("cell.tal:{}", kind.error);
            projects.push((format!("{form} {}", kind.name), folder, expected));
        }
    }
    projects
}

fn assert_compile_errors(engine: &str) {
    let mut wrong = Vec::new();
    for (name, folder, expected) in wrong_projects() {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("check")
            .arg(folder.join("main.tal"))
            .args(["--engine", engine])
            .output()
            .unwrap();
        let error = String::from_utf8_lossy(&output.stderr);
        if output.status.code() != Some(2) || !error.contains(&expected) {
            wrong.push(format!("{name}: {:?} {error}", output.status.code()));
        }
    }
    assert!(wrong.is_empty(), "{engine}:\n{}", wrong.join("\n"));
}

#[test]
fn a_hidden_name_is_the_same_compile_error_on_native_tlc_and_z3() {
    for engine in ["native", "tlc", "symbolic"] {
        assert_compile_errors(engine);
    }
}

fn twin_results(form: &str, arguments: &[&str]) -> Vec<(String, String)> {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(format!("{FIXTURES}/{form}/main.tal"))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{form}: {error}: {}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let mut results = report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{form}: {report}"))
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap_or_default().to_string(),
                job["actual"].as_str().unwrap_or_default().to_string(),
            )
        })
        .filter(|(property, _)| property != "<structural>")
        .collect::<Vec<_>>();
    results.sort();
    results
}

fn assert_twins(arguments: &[&str], holds: &str) {
    for form in FORMS {
        let mut expected = if form == "mapped" {
            vec![("c", holds), ("never_two", "Counterexample")]
        } else {
            vec![("below_top", holds), ("never_two", "Counterexample")]
        }
        .into_iter()
        .map(|(property, result)| (property.to_string(), result.to_string()))
        .collect::<Vec<_>>();
        expected.sort();
        assert_eq!(
            twin_results(form, arguments),
            expected,
            "{form} {arguments:?}"
        );
    }
}

#[test]
fn twins_that_declare_or_load_the_names_give_their_own_results_on_native() {
    assert_twins(&["--engine", "native", "--workers", "2"], "Holds");
}
