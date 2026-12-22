use crate::support;
use std::{collections::BTreeMap, process::Command};
use talia::{backend, check, modules};

const GO_K: &str = "pub action go(k: Int) {\n  require n == 0 && k in 1..2\n  next { n' = k }\n}\n";

pub(super) const STEP: &str =
    "\nstep {\n  choose {\n    choose k in 1..2 { go(k) }\n    next {}\n  }\n}\n\nspec main {}\n";

pub(super) const FORMS: [(&str, &str); 6] = [
    ("plain", "a"),
    ("indexed", "cs"),
    ("mapped", "c"),
    ("mapped_ref", "c"),
    ("mapped_indexed", "cs"),
    ("mapped_indexed_ref", "cs"),
];

const NOT_A_VALUE: &str =
    "actions cannot be used as values; use the action in step, or test it in a step invariant";

const REFUSED: [(&str, &str, &str, &str); 14] = [
    (
        "next_call",
        "pub action other {\n  require n == 0\n  next { n' = if go(1) { 2 } else { 1 } }\n}\n",
        "12:18",
        NOT_A_VALUE,
    ),
    (
        "no_next",
        "pub action other {\n  require n == 0\n}\n",
        "11:3",
        "an action path needs a transition; use next {} for an intentional unchanged transition",
    ),
    (
        "two_next",
        "pub action other {\n  require n == 0\n  next { n' = 1 }\n  next { n' = 2 }\n}\n",
        "13:3",
        "multiple transitions on one path; use choose for alternatives",
    ),
    (
        "overlap",
        "pub action other {\n  require n == 0\n  next {\n    n' = 1\n    n' = 2\n  }\n}\n",
        "14:5",
        "overlapping updates to {i}.n; first write at cell.tal[main.tal::{i}]:13:5",
    ),
    (
        "overlap_update",
        "update set_one() { n' = 1 }\n\npub action other {\n  require n == 0\n  next {\n    n' = 2\n    set_one()\n  }\n}\n",
        "10:20",
        "overlapping updates to {i}.n; first write at cell.tal[main.tal::{i}]:15:5",
    ),
    (
        "guard_step_invariant",
        "invariant moved { n' >= n }\n\npub action other {\n  require moved\n  next { n' = 2 }\n}\n",
        "13:11",
        "{i}.moved is a step invariant: it reads the state after the step, so only an invariant or an action constraint can read it",
    ),
    (
        "reach_prime",
        "reach r { n' == 1 }\n",
        "10:11",
        "reach checks states, not steps; a property about a step is an invariant: invariant r { {i}.n' > {i}.n }",
    ),
    (
        "prime_guard",
        "pub action other {\n  require n' == 1\n  next { n' = 1 }\n}\n",
        "11:11",
        "primed state values may be read only inside next or an invariant",
    ),
    (
        "fn_invoke",
        "fn f() -> Bool { n == 0 }\n\npub action other {\n  f\n}\n",
        "13:3",
        "{i}.f is not an action",
    ),
    (
        "update_invoke",
        "update u() { n' = 2 }\n\npub action other {\n  require n == 0\n  u\n}\n",
        "14:3",
        "update {i}.u cannot be used as an action reference; apply it inside next",
    ),
    (
        "update_in_require",
        "update keep() { next {} }\n\npub action other {\n  require keep()\n  next {}\n}\n",
        "13:11",
        "update {i}.keep may be called only inside next",
    ),
    (
        "unused_update",
        "update bad() { n' = True }\n",
        "10:16",
        "incompatible types: Int and Bool",
    ),
    (
        "update_recursion",
        "update first() { second() }\n\nupdate second() { first() }\n",
        "10:1",
        "recursive updates are not allowed",
    ),
    (
        "write_param",
        "pub action other(k: Int) {\n  require n == 0\n  next { k' = 1 }\n}\n",
        "12:10",
        "unknown state k",
    ),
];

pub(super) fn module(body: &str, step: &str) -> String {
    format!("pub state n: Int\n\ninit {{ n = 0 }}\n\n{GO_K}\n{body}{step}")
}

pub(super) fn entry(form: &str, other: bool, extra: &str) -> String {
    let (concrete, instance, step, refined) = match form.trim_end_matches("_ref") {
        "plain" => (
            "",
            "inst a = cell()",
            "choose k in 1..2 { a.go(k) }\n    a.other",
            "a",
        ),
        "indexed" => (
            "",
            "inst cs[i in 0..1] = cell()",
            "choose i in 0..1 { choose k in 1..2 { cs[i].go(k) } }\n    choose i in 0..1 { cs[i].other }",
            "cs",
        ),
        "mapped" => (
            "state x: Int\n\ninit { x = 0 }\n\naction up(k: Int) {\n  require x == 0 && k in 1..2\n  next { x' = k }\n}\n\n",
            "inst c = cell() maps { n = x }",
            "choose k in 1..2 { up(k) }",
            "c",
        ),
        _ => (
            "state xs[0..1]: Int\n\ninit { xs |-> 0 }\n\naction up(i: Int, k: Int) {\n  require i in 0..1 && xs[i] == 0 && k in 1..2\n  next { xs'[i] = k }\n}\n\n",
            "inst cs[i in 0..1] = cell() maps { n = xs[i] }",
            "choose i in 0..1 { choose k in 1..2 { up(i, k) } }",
            "cs",
        ),
    };
    let step = if other {
        step
    } else {
        step.split("\n    ").next().unwrap()
    };
    let spec = if form.ends_with("_ref") {
        format!("spec main {{\n  refines {refined}\n}}\n")
    } else {
        "spec main {}\n".into()
    };
    format!(
        "use cell\n\n{concrete}{instance}\n\nstep {{\n  choose {{\n    {step}\n    next {{}}\n  }}\n}}\n\n{extra}{spec}"
    )
}

pub(super) fn compiled(main: String, cell: String) -> String {
    let files = [
        ("main.tal".to_string(), main),
        ("cell.tal".to_string(), cell),
    ];
    let provider =
        modules::FileMapProvider::new(files.into_iter().collect::<BTreeMap<_, _>>()).unwrap();
    let project = match modules::load(&provider, "main.tal") {
        Ok(project) => project,
        Err(error) => return error.to_string(),
    };
    let checked = match check::check_with_names(project.declarations, project.names) {
        Ok(checked) => checked,
        Err(error) => return error.to_string(),
    };
    match backend::resolve::resolve(&checked) {
        Ok(_) => "compiles".into(),
        Err(mut error) => {
            error.message = checked.names.translate_text(&error.message);
            error.to_string()
        }
    }
}

#[test]
fn a_module_that_a_plain_instance_refuses_gives_its_error_in_every_mapped_form() {
    let mut wrong = Vec::new();
    for (case, body, place, text) in REFUSED {
        for (form, instance) in FORMS {
            let result = compiled(entry(form, false, ""), module(body, STEP));
            let at = format!("cell.tal[main.tal::{instance}]:");
            let expected = format!("{at}{place}: {}", text.replace("{i}", instance));
            if result != expected {
                wrong.push(format!("{case} {form}: {result}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_step_of_a_mapped_module_is_checked_with_or_without_refines() {
    let cell = module("", "\nstep {\n  go(1)\n  go(2)\n}\n\nspec main {}\n");
    for (form, instance) in &FORMS[2..] {
        assert_eq!(
            compiled(entry(form, false, ""), cell.clone()),
            format!(
                "cell.tal[main.tal::{instance}]:13:3: multiple transitions on one path; use choose for alternatives"
            ),
            "{form}"
        );
    }
}

#[test]
fn a_spec_of_a_mapped_module_is_checked_only_by_refines() {
    let step = STEP.replace("spec main {}", "spec main {\n  run nothing\n}");
    let cell = module("", &step);
    for (form, _) in FORMS.iter().filter(|(form, _)| !form.ends_with("_ref")) {
        assert_eq!(
            compiled(entry(form, false, ""), cell.clone()),
            "compiles",
            "{form}"
        );
    }
    let folder = crate::support::test_folder("mapped_alone_spec");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("main.tal"), entry("mapped_ref", false, "")).unwrap();
    std::fs::write(folder.join("cell.tal"), &cell).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("validate")
        .arg(folder.join("main.tal"))
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{error}");
    assert!(error.contains("unknown scenario nothing"), "{error}");
}

#[test]
fn a_mapped_action_that_calls_an_action_in_next_is_a_compile_error_on_native() {
    let folder = crate::support::test_folder("mapped_alone_next_call");
    std::fs::create_dir_all(&folder).unwrap();
    let extra = "invariant never { !c.other }\n\n";
    std::fs::write(folder.join("main.tal"), entry("mapped", false, extra)).unwrap();
    std::fs::write(folder.join("cell.tal"), module(REFUSED[0].1, STEP)).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(["--engine", "native", "--workers", "2"])
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{error}");
    assert!(
        error.contains(&format!("main.tal::c]:12:18: {NOT_A_VALUE}")),
        "{error}"
    );
}

fn assert_twins(arguments: &[&str], holds: &str) {
    let other = "pub action other {\n  require n == 0\n  next { n' = 2 }\n}\n";
    let step = STEP.replace("    next {}\n  }", "    other\n    next {}\n  }");
    for (form, instance) in FORMS {
        let reader = if form.contains("indexed") {
            format!("{instance}[0]")
        } else {
            instance.to_string()
        };
        let extra = format!(
            "invariant apart {{ !({reader}.other && {reader}.go(1)) }}\n\ninvariant never {{ !{reader}.other }}\n\n"
        );
        let folder = crate::support::test_folder("mapped_alone_twins").join(form);
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join("main.tal"), entry(form, true, &extra)).unwrap();
        std::fs::write(folder.join("cell.tal"), module(other, &step)).unwrap();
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
                (
                    job["property"].as_str().unwrap().to_string(),
                    job["actual"].as_str().unwrap().to_string(),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let mut expected = BTreeMap::from([
            ("apart".to_string(), holds.to_string()),
            ("never".to_string(), "Counterexample".to_string()),
        ]);
        if form.ends_with("_ref") {
            expected.insert(instance.to_string(), holds.to_string());
        }
        assert_eq!(jobs, expected, "{form} {arguments:?}");
    }
}

#[test]
fn twins_that_compile_give_equal_verdicts_in_every_form_on_native() {
    assert_twins(&["--engine", "native", "--workers", "2"], "Holds");
}

#[test]
fn twins_that_compile_give_equal_verdicts_in_every_form_on_z3() {
    let test = "twins_that_compile_give_equal_verdicts_in_every_form_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_twins(&["--engine", "symbolic", "--length", "3"], "BoundedHolds");
}

mod tool_tlc {
    use super::*;

    #[test]
    fn twins_that_compile_give_equal_verdicts_in_every_form_on_tlc() {
        let test = "twins_that_compile_give_equal_verdicts_in_every_form_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let arguments = [
            "--engine",
            "tlc",
            "--workers",
            "2",
            "--memory-limit",
            "3000",
        ];
        assert_twins(&arguments, "Holds");
    }
}
