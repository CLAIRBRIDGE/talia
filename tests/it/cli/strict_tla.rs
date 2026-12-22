use std::process::{Command, Output};
use talia::{backend, check, modules};

const MODELS: &str = "tests/fixtures/emitter-facts";

const MODELS_UNREAD: &[(&str, &str)] = &[
    ("lazy-values/const_lazy", "lazy_value"),
    ("lazy-values/derived_lazy", "lazy_value"),
    ("lazy-values/filter_subsets", "lazy_value"),
    ("lazy-values/fn_result_map", "lazy_value"),
    ("lazy-values/let_lazy", "lazy_value"),
    ("lazy-values/map_filter_domain", "lazy_value"),
    ("lazy-values/parameter_domain_map", "lazy_value"),
    ("lazy-values/r3c_local_short_circuit", "lazy_value"),
    ("strict-args/case_wildcard_scrutinee", "unread_argument"),
    ("strict-args/derived_name", "unread_argument"),
    ("strict-args/derived_name_action", "unread_argument"),
    ("strict-args/unread_record_field", "unread_argument"),
    ("range-force/absent_key_argument", "unread_argument"),
    ("range-force/unread_failing_argument", "unread_argument"),
];

fn path(file: &str) -> String {
    format!("{MODELS}/{file}.tal")
}

fn failure(file: &str) -> String {
    let text = std::fs::read_to_string(path(file)).unwrap();
    text.lines()
        .find_map(|line| line.strip_prefix("# expect: "))
        .unwrap()
        .to_string()
}

fn check(file: &str, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(path(file))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap()
}

fn report(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{error}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn jobs(report: &serde_json::Value) -> &Vec<serde_json::Value> {
    report["jobs"].as_array().unwrap()
}

fn fails(file: &str, report: &serde_json::Value) -> bool {
    let failure = failure(file);
    jobs(report).iter().any(|job| {
        job["actual"] == "ToolError"
            && job["error"]
                .as_str()
                .is_some_and(|error| error.contains(&failure))
    })
}

fn warnings(report: &serde_json::Value, kind: &str) -> usize {
    report["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|warning| warning["kind"] == kind)
        .count()
}

fn compile(file: &str, strict_tla: bool, passes: backend::TlaPasses) -> backend::Compilation {
    let path = std::path::PathBuf::from(path(file));
    let provider = modules::DiskProvider::new(&path).unwrap();
    let project = modules::load(&provider, provider.entry()).unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let options = backend::CompileOptions {
        tla_passes: passes,
        strict_tla,
        ..Default::default()
    };
    backend::compile_with_options(&checked, "Model", options).unwrap()
}

#[test]
fn native_reports_a_failing_value_that_nothing_reads() {
    let mut wrong = vec![];
    for (file, _) in MODELS_UNREAD {
        let report = report(&check(file, &[]));
        if !fails(file, &report) {
            wrong.push(format!("{file}: {report}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_flag_moves_each_value_from_a_warning_to_a_force() {
    let mut wrong = vec![];
    for (file, _) in MODELS_UNREAD {
        for passes in [
            backend::TlaPasses::default(),
            backend::TlaPasses::facts(),
            backend::TlaPasses::no_proofs(),
        ] {
            let off = compile(file, false, passes);
            let on = compile(file, true, passes);
            if off.artifacts.unforced.is_empty() || !on.artifacts.unforced.is_empty() {
                wrong.push(format!("{file} {passes:?}: not recorded off and only off"));
            }
            if on.artifacts.source == off.artifacts.source {
                wrong.push(format!(
                    "{file} {passes:?}: the flag does not change the text"
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_strict_reference_forces_an_argument_that_cannot_fail() {
    let source = "state x: Int\nfn ignore(v: Bool) -> Int { 1 }\ninit { x = 0 }\n\
                  step { next {} }\ninvariant ok { ignore(x == 0) == 1 }\nspec main {}\n";
    let checked = check::check(talia::parser::parse("total.tal", source).unwrap()).unwrap();
    let compile = |strict_tla, tla_passes| {
        let options = backend::CompileOptions {
            tla_passes,
            strict_tla,
            ..Default::default()
        };
        backend::compile_with_options(&checked, "Model", options).unwrap()
    };
    let rule = |compilation: &backend::Compilation| {
        compilation
            .target
            .ledger
            .entries
            .iter()
            .filter(|fact| fact.rule == "strict-args")
            .count()
    };
    let default = compile(true, backend::TlaPasses::default());
    let reference = compile(true, backend::TlaPasses::no_proofs());
    assert_eq!(rule(&default), 1, "{}", default.artifacts.source);
    assert_ne!(default.artifacts.source, reference.artifacts.source);
    assert!(reference.target.ledger.entries.is_empty());
    let off = compile(false, backend::TlaPasses::default());
    assert_eq!(rule(&off), 0);
    assert!(
        off.artifacts.unforced.is_empty(),
        "a total argument cannot fail"
    );
}

#[test]
fn no_warning_for_an_eager_domain_or_a_body_that_cannot_fail() {
    for source in [
        "state y: Int\ninit { y = 0 }\nstep { next {} }\ninvariant ok { let f = {k in 1..2 |-> 10 // k}\n f[1] == 10 }\nspec main {}\n",
        "state y: Int\ninit { y = 0 }\nstep { next {} }\ninvariant ok { let f = {s in set.subsets({1, 2}) |-> set.is_empty(s)}\n !f[{1}] }\nspec main {}\n",
        "state y: Int\nfn half(v: Int) -> Int { v // 2 }\ninit { y = 0 }\nstep { next {} }\ninvariant ok { half(10 // (y + 1)) == 5 }\nspec main {}\n",
    ] {
        let parsed = talia::parser::parse("eager.tal", source).unwrap();
        let checked = check::check(parsed).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        assert!(compilation.artifacts.unforced.is_empty(), "{source}");
    }
}

#[test]
fn a_named_function_passed_as_a_value_is_warned_or_forced() {
    let compile = |body: &str, strict_tla| {
        let source = format!(
            "use talia:functions {{ fold_set }}\nstate x: Int\ninit {{ x = 0 }}\n\
             fn h(total: Int, v: 0..3) -> Int {{ {body} }}\nstep {{ next {{ x' = x }} }}\n\
             invariant ok {{ fold_set({{x + 5}}, h, 0) >= 0 }}\nspec main {{}}\n"
        );
        let files = std::collections::BTreeMap::from([("model.tal".to_string(), source)]);
        let provider = modules::FileMapProvider::new(files).unwrap();
        let project = modules::load(&provider, "model.tal").unwrap();
        let checked = check::check_with_names(project.declarations, project.names).unwrap();
        let options = backend::CompileOptions {
            strict_tla,
            ..Default::default()
        };
        backend::compile_with_options(&checked, "Model", options).unwrap()
    };
    let off = compile("total", false);
    let on = compile("total", true);
    assert_eq!(off.artifacts.unforced.len(), 1, "{}", off.artifacts.source);
    assert!(on.artifacts.unforced.is_empty(), "{}", on.artifacts.source);
    assert_ne!(on.artifacts.source, off.artifacts.source);
    let read = compile("total + v", false).artifacts;
    assert!(read.unforced.is_empty(), "{}", read.source);
}

mod tool_tlc;
mod tool_z3;
