use super::*;
use crate::support;
use std::collections::BTreeMap;
use talia::{check, modules};

const MODULES: &str = "cap_modules";

const FORMS: [(&str, &[(&str, bool)]); 6] = [
    (
        "plain",
        &[
            ("idle_filters", true),
            ("twin_idle_fires", false),
            ("twin_busy_fires", false),
        ],
    ),
    (
        "indexed",
        &[
            ("idle_filters", true),
            ("twin_idle_fires", false),
            ("twin_busy_fires", false),
        ],
    ),
    (
        "nested",
        &[
            ("idle_filters", true),
            ("twin_idle_fires", false),
            ("twin_busy_fires", false),
        ],
    ),
    ("mapped_idle", &[("c", false)]),
    ("mapped_busy", &[("c", true)]),
    (
        "used",
        &[
            ("filters", true),
            ("body_reads_the_constructor", true),
            ("twin_low_found", false),
        ],
    ),
];

const HELP: &str = "help: a capitalized name in a pattern matches a constructor; a binder name starts with a lower-case letter: write";

fn assert_module_forms(arguments: &[&str], holds: &str) {
    for (file, expected) in FORMS {
        assert_results(&format!("{MODULES}/{file}"), arguments, holds, expected);
    }
}

#[test]
fn native_reads_a_capitalized_binder_of_a_module_as_its_constructor() {
    assert_module_forms(&["--engine", "native", "--workers", "2"], "Holds");
}

#[test]
fn z3_reads_a_capitalized_binder_of_a_module_as_its_constructor() {
    let test = "z3_reads_a_capitalized_binder_of_a_module_as_its_constructor";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_module_forms(&["--engine", "symbolic", "--length", "2"], "BoundedHolds");
}

#[test]
fn a_wrong_binder_in_an_instance_is_the_same_compile_error_on_every_engine() {
    let expected = format!("unknown constructor On in a `choose` binder\n{HELP} on");
    for engine in ["native", "tlc", "symbolic", "apalache"] {
        let output = check(&format!("{MODULES}/wrong/plain"), &["--engine", engine]);
        let error = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{engine}: {output:?}");
        assert!(
            error.contains(&format!("cell.tal:12:10: {expected}")),
            "{engine}: {error}"
        );
    }
}

const CELL: &str = "param phase_t: Type
param on: phase_t
pub state count: 0..3
init { count = 0 }
pub action inc {
  require count < 2
  choose @ in {on} { next { count' = count + 1 } }
}
step {
  choose {
    inc
    next {}
  }
}
spec main {}
";

const PHASE: &str = "type Phase {\n  Off\n  On\n}\n";

fn form(name: &str) -> Vec<(&'static str, String)> {
    let entry = match name {
        "plain" => {
            "use cell\ninst a = cell(phase_t = Phase, on = On)\nstep { choose {\n a.inc\n next {}\n } }\nspec main {}\n"
        }
        "indexed" => {
            "use cell\ninst cells[i in 0..1] = cell(phase_t = Phase, on = On)\nstep { choose {\n choose i in 0..1 { cells[i].inc }\n next {}\n } }\nspec main {}\n"
        }
        "mapped" => {
            "use cell\nstate concrete: 0..3\ninit { concrete = 0 }\naction inc {\n require concrete < 2\n next { concrete' = concrete + 1 }\n}\ninst c = cell(phase_t = Phase, on = On) maps { count = concrete }\nstep { choose {\n inc\n next {}\n } }\nspec main { refines c }\n"
        }
        "nested" => {
            "use outer\ninst a = outer(outer_t = Phase, on2 = On)\nstep { choose {\n a.go\n next {}\n } }\nspec main {}\n"
        }
        "used" => {
            "use lib\nstate x: Int\ninit { x = 0 }\nstep { next {} }\ninvariant p { lib.has({On}) }\nspec main {}\n"
        }
        _ => {
            "state count: 0..3\ninit { count = 0 }\naction inc {\n require count < 2\n choose @ in {On} { next { count' = count + 1 } }\n}\nstep { choose {\n inc\n next {}\n } }\nspec main {}\n"
        }
    };
    vec![
        ("main.tal", format!("{PHASE}{entry}")),
        ("cell.tal", CELL.into()),
        (
            "outer.tal",
            "use cell\nparam outer_t: Type\nparam on2: outer_t\ninst b = cell(phase_t = outer_t, on = on2)\npub action go { b.inc }\nstep { next {} }\n".into(),
        ),
        (
            "lib.tal",
            "pub fn has(xs: Set(a)) -> Bool { any @ in xs { True } }\n".into(),
        ),
    ]
}

fn compiled(files: Vec<(&str, String)>, binder: &str) -> String {
    let files = files
        .into_iter()
        .map(|(name, text)| (name.to_string(), text.replace('@', binder)))
        .collect::<BTreeMap<_, _>>();
    let provider = modules::FileMapProvider::new(files).unwrap();
    match modules::load(&provider, "main.tal") {
        Err(error) => error.to_string(),
        Ok(project) => match check::check_with_names(project.declarations, project.names) {
            Err(error) => error.to_string(),
            Ok(_) => "compiles".into(),
        },
    }
}

#[test]
fn a_capitalized_binder_that_a_module_does_not_declare_is_rejected_in_every_form() {
    let mut wrong = Vec::new();
    for (form_name, place) in [
        ("plain", "a `choose` binder"),
        ("indexed", "a `choose` binder"),
        ("mapped", "a `choose` binder"),
        ("nested", "a `choose` binder"),
        ("used", "an `any` binder"),
        ("entry", "a `choose` binder"),
    ] {
        for binder in ["On", "Off", "Waiting"] {
            let result = compiled(form(form_name), binder);
            let lower = binder.to_lowercase();
            let expected = format!("unknown constructor {binder} in {place}\n{HELP} {lower}");
            let entry_constructor = form_name == "entry" && binder != "Waiting";
            let right = if entry_constructor {
                result == "compiles"
            } else {
                result.contains(&expected)
            };
            if !right {
                wrong.push(format!("{form_name} {binder}: {result}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

mod tool_tlc {
    use super::*;

    #[test]
    fn tlc_reads_a_capitalized_binder_of_a_module_as_its_constructor() {
        let test = "tlc_reads_a_capitalized_binder_of_a_module_as_its_constructor";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_module_forms(&["--engine", "tlc", "--workers", "2"], "Holds");
    }
}
