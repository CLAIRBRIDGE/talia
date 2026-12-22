use std::{collections::BTreeMap, process::Command};
use talia::{check, modules};

mod explicit_calls;
mod tool_tlc;
mod tool_z3;

const FORMS: [(&str, &str); 4] = [
    ("plain", "a.go"),
    ("indexed", "cs.go"),
    ("mapped", "c.go"),
    ("mapped_indexed", "cs.go"),
];

const GO: &str = "pub action go {\n  require n == 0\n  next { n' = 1 }\n}\n";

const GO_K: &str = "pub action go(k: Int) {\n  require n == 0 && k in 1..2\n  next { n' = k }\n}\n";

fn module(form: &str, body: &str, parameter: bool) -> String {
    let line = if parameter {
        "choose k in 1..2 { go(k) }"
    } else {
        "go"
    };
    let step = if form.starts_with("mapped") {
        format!("\nstep {{\n  choose {{\n    {line}\n    next {{}}\n  }}\n}}\n\nspec main {{}}\n")
    } else {
        String::new()
    };
    format!("pub state n: Int\n\ninit {{ n = 0 }}\n\n{body}{step}")
}

fn entry(form: &str, parameter: bool) -> String {
    let call = |action: &str| {
        if parameter {
            format!("choose k in 1..2 {{ {action}(k) }}")
        } else {
            action.to_string()
        }
    };
    let (concrete, instance, step, reader) = match form {
        "plain" => (String::new(), "inst a = cell()", call("a.go"), "a"),
        "indexed" => (
            String::new(),
            "inst cs[i in 0..1] = cell()",
            format!("choose i in 0..1 {{ {} }}", call("cs[i].go")),
            "cs[0]",
        ),
        "mapped" => (
            format!(
                "state x: Int\n\ninit {{ x = 0 }}\n\naction up{} {{\n  require x == 0{}\n  next {{ x' = {} }}\n}}\n\n",
                if parameter { "(k: Int)" } else { "" },
                if parameter { " && k in 1..2" } else { "" },
                if parameter { "k" } else { "1" },
            ),
            "inst c = cell() maps { n = x }",
            call("up"),
            "c",
        ),
        _ => (
            format!(
                "state xs[0..1]: Int\n\ninit {{ xs |-> 0 }}\n\naction up(i: Int{}) {{\n  require i in 0..1 && xs[i] == 0{}\n  next {{ xs'[i] = {} }}\n}}\n\n",
                if parameter { ", k: Int" } else { "" },
                if parameter { " && k in 1..2" } else { "" },
                if parameter { "k" } else { "1" },
            ),
            "inst cs[i in 0..1] = cell() maps { n = xs[i] }",
            format!(
                "choose i in 0..1 {{ {} }}",
                if parameter {
                    "choose k in 1..2 { up(i, k) }"
                } else {
                    "up(i)"
                }
            ),
            "cs[0]",
        ),
    };
    format!(
        "use cell\n\n{concrete}{instance}\n\nstep {{\n  choose {{\n    {step}\n    next {{}}\n  }}\n}}\n\ninvariant probe {{ {reader}.took }}\n\nspec main {{}}\n"
    )
}

fn compiled(main: String, cell: String) -> String {
    let files = [
        ("main.tal".to_string(), main),
        ("cell.tal".to_string(), cell),
    ];
    let provider =
        modules::FileMapProvider::new(files.into_iter().collect::<BTreeMap<_, _>>()).unwrap();
    match modules::load(&provider, "main.tal") {
        Err(error) => error.to_string(),
        Ok(project) => match check::check_with_names(project.declarations, project.names) {
            Err(error) => error.to_string(),
            Ok(_) => "compiles".into(),
        },
    }
}

const NOT_A_VALUE: &str =
    "actions cannot be used as values; use the action in step, or test it in a step invariant";

#[test]
fn a_bare_action_read_gives_the_error_of_the_plain_instance_in_every_form() {
    let reads = [
        (
            "parameter",
            format!("{GO_K}\ninvariant took {{ go => n' >= 1 }}\n"),
            true,
            "10:18",
        ),
        (
            "derived",
            format!("{GO}\nderived d = go\n\ninvariant took {{ d || n >= 0 }}\n"),
            false,
            "10:13",
        ),
        (
            "fn",
            format!("{GO}\nfn f() -> Bool {{ go }}\n\ninvariant took {{ f() => n' == 1 }}\n"),
            false,
            "10:18",
        ),
    ];
    let mut wrong = Vec::new();
    for (read, body, parameter, place) in &reads {
        for (form, action) in FORMS {
            let text = if *read == "parameter" {
                format!("action {action} needs arguments in this step invariant")
            } else {
                NOT_A_VALUE.to_string()
            };
            let result = compiled(entry(form, *parameter), module(form, body, *parameter));
            if !(result.starts_with("cell.tal[") && result.ends_with(&format!("]:{place}: {text}")))
            {
                wrong.push(format!("{read} {form}: {result}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_bare_action_read_in_a_step_invariant_compiles_in_every_form() {
    let body = format!("{GO}\ninvariant took {{ go => n' == 1 }}\n");
    for (form, _) in FORMS {
        let result = compiled(entry(form, false), module(form, &body, false));
        assert_eq!(result, "compiles", "{form}");
    }
}

fn entry_read(indexed: bool) -> String {
    let (instances, read) = if indexed {
        ("inst cs[i in 0..1] = cell() maps { n = xs[i] }", "cs[1].go")
    } else {
        (
            "inst c0 = cell() maps { n = xs[0] }\n\ninst c1 = cell() maps { n = xs[1] }",
            "c1.go",
        )
    };
    let relation = "(xs[1] == 0 && xs'[1] == 1)";
    format!(
        "use cell\n\nstate xs[0..1]: Int\n\ninit {{ xs |-> 0 }}\n\naction up(i: Int) {{\n  require i in 0..1 && xs[i] == 0\n  next {{ xs'[i] = 1 }}\n}}\n\n{instances}\n\nstep {{\n  choose {{\n    choose i in 0..1 {{ up(i) }}\n    next {{}}\n  }}\n}}\n\ninvariant probe_ok {{ {read} == {relation} }}\n\ninvariant probe_bad {{ {read} => xs'[0] == 1 }}\n\ninvariant hand_bad {{ {relation} => xs'[0] == 1 }}\n\nspec main {{}}\n"
    )
}

pub(super) fn assert_entry_reads(arguments: &[&str], holds: &str) {
    let root = crate::support::test_folder("mapped_reads");
    for indexed in [false, true] {
        let folder = root.join(if indexed { "indexed" } else { "plain" });
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join("main.tal"), entry_read(indexed)).unwrap();
        std::fs::write(folder.join("cell.tal"), module("mapped", GO, false)).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("check")
            .arg(folder.join("main.tal"))
            .args(arguments)
            .args(["--json", "--timeout", "120"])
            .output()
            .unwrap();
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
        let jobs = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["property"] != "<structural>")
            .map(|job| {
                let calls = job["trace"]["steps"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .skip(1)
                    .map(|step| step["action"]["call"].as_str().unwrap_or("").to_string())
                    .collect::<Vec<_>>();
                (
                    job["property"].as_str().unwrap().to_string(),
                    (job["actual"].as_str().unwrap().to_string(), calls),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let failed = ("Counterexample".to_string(), vec!["up(1)".to_string()]);
        let expected = BTreeMap::from([
            ("probe_ok".to_string(), (holds.to_string(), Vec::new())),
            ("probe_bad".to_string(), failed.clone()),
            ("hand_bad".to_string(), failed),
        ]);
        assert_eq!(jobs, expected, "indexed {indexed} {arguments:?}");
    }
}

#[test]
fn an_entry_read_of_a_mapped_action_is_its_relation_on_native() {
    assert_entry_reads(&["--engine", "native", "--workers", "2"], "Holds");
}
