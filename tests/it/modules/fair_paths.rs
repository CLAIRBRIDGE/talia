use std::collections::BTreeMap;
use std::fmt::Write;
use talia::{backend, check, explore, modules, trace::Actual};

mod tool_tlc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    Alone,
    Direct,
    Guarded,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Change {
    Own,
    Fragment,
    Blocked,
}

#[derive(Clone, Debug)]
pub(super) struct Twin {
    pub(super) name: String,
    pub(super) abstract_module: String,
    pub(super) model: String,
    pub(super) expected: Actual,
}

fn twin(bits: usize, step: Step, change: Change, fair_up: bool, expected: Actual) -> Twin {
    let mut module = String::from("pub state a: Int\n");
    for bit in 0..bits {
        writeln!(module, "pub state b{bit}: Bool").unwrap();
    }
    module.push_str("init {\n  a = 0\n");
    for bit in 0..bits {
        writeln!(module, "  b{bit} = False").unwrap();
    }
    module.push_str("}\n");
    for bit in 0..bits {
        let (keep, set) = match (change, bit) {
            (Change::Fragment | Change::Blocked, 0) => ("True", "!b0".to_string()),
            (Change::Blocked, 1) => ("b1", "b1".to_string()),
            _ => ("True", format!("b{bit}")),
        };
        writeln!(
            module,
            "update u{bit}() {{\n  choose {{\n    action {{\n      require {keep}\n      next {{ b{bit}' = b{bit} }}\n    }}\n    action {{\n      require {set}\n      next {{ b{bit}' = True }}\n    }}\n  }}\n}}"
        )
        .unwrap();
    }
    module.push_str("pub action go {\n  next {\n");
    if change == Change::Own {
        module.push_str("    a' = 1\n");
    }
    for bit in 0..bits {
        writeln!(module, "    u{bit}()").unwrap();
    }
    module.push_str("  }\n}\n");
    module.push_str("pub action small {\n  require a == 5\n  next { a' = 6 }\n}\n");
    module.push_str("pub action other {\n  require a == 0\n  next { a' = 1 }\n}\n");
    match step {
        Step::Alone => module.push_str("step { go }\nspec main {\n  fair go\n"),
        Step::Direct => module.push_str(
            "step {\n  choose {\n    go\n    small\n    other\n  }\n}\nspec main {\n  fair go\n  fair small\n",
        ),
        Step::Guarded => module.push_str(
            "pub action gated {\n  require a < 9\n  go\n}\nstep {\n  choose {\n    gated\n    small\n    other\n  }\n}\nspec main {\n  fair go\n  fair small\n",
        ),
    }
    module.push_str("  allow Deadlock\n}\n");

    let mut model = String::from("use abs\nstate x: Int\ninst m = abs() maps {\n  a = x\n");
    for bit in 0..bits {
        writeln!(model, "  b{bit} = False").unwrap();
    }
    model.push_str(
        "}\ninit { x = 0 }\naction up {\n  require x == 0\n  next { x' = 1 }\n}\nstep { up }\nspec main {\n  refines m\n",
    );
    if fair_up {
        model.push_str("  fair up\n");
    }
    model.push_str("  allow Deadlock\n}\n");
    Twin {
        name: format!(
            "bits{bits}-{step:?}-{change:?}-{}",
            if fair_up { "fair" } else { "unfair" }
        ),
        abstract_module: module,
        model,
        expected,
    }
}

pub(super) fn twins(bits: &[usize]) -> Vec<Twin> {
    let (holds, fails) = (Actual::Holds, Actual::Counterexample);
    let mut output = Vec::new();
    for &bits in bits {
        output.push(twin(bits, Step::Direct, Change::Own, true, holds.clone()));
        output.push(twin(bits, Step::Direct, Change::Own, false, fails.clone()));
        output.push(twin(bits, Step::Alone, Change::Own, true, holds.clone()));
        output.push(twin(
            bits,
            Step::Direct,
            Change::Fragment,
            true,
            fails.clone(),
        ));
        output.push(twin(
            bits,
            Step::Direct,
            Change::Blocked,
            false,
            holds.clone(),
        ));
    }
    output
}

pub(super) fn guarded_twins(bits: usize) -> Vec<Twin> {
    vec![
        twin(bits, Step::Guarded, Change::Own, true, Actual::Holds),
        twin(
            bits,
            Step::Guarded,
            Change::Own,
            false,
            Actual::Counterexample,
        ),
        twin(
            bits,
            Step::Guarded,
            Change::Fragment,
            true,
            Actual::Counterexample,
        ),
    ]
}

pub(super) fn guard_proved(twin: &Twin) -> bool {
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        ("abs.tal".to_string(), twin.abstract_module.clone()),
        ("model.tal".to_string(), twin.model.clone()),
    ]))
    .unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names)
        .unwrap_or_else(|error| panic!("{}: {}", twin.name, error.message));
    checked
        .declarations
        .iter()
        .all(|declaration| match &declaration.kind {
            talia::ast::DeclKind::Spec { refinements, .. } => refinements
                .iter()
                .all(|refinement| refinement.fairness_note.is_none()),
            _ => true,
        })
}

fn native(twin: &Twin) -> (Actual, Vec<String>) {
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        ("abs.tal".to_string(), twin.abstract_module.clone()),
        ("model.tal".to_string(), twin.model.clone()),
    ]))
    .unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names)
        .unwrap_or_else(|error| panic!("{}: {}", twin.name, error.message));
    let warnings = check::warnings(&checked)
        .into_iter()
        .map(|warning| warning.message)
        .collect();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let actual = report
        .jobs
        .into_iter()
        .find(|job| job.kind == "refinement_fairness")
        .expect("a refinement fairness job")
        .actual;
    (actual, warnings)
}

#[test]
fn the_guard_of_a_fair_action_is_exact_past_1000_paths() {
    for twin in twins(&[9, 10, 12]) {
        let (actual, warnings) = native(&twin);
        assert_eq!(actual, twin.expected, "{}", twin.name);
        assert!(
            !warnings.iter().any(|warning| warning.contains("paths")),
            "{}: {warnings:?}",
            twin.name
        );
    }
}

#[test]
fn a_guarded_step_keeps_the_guard_exact_and_warns_of_its_size() {
    for twin in guarded_twins(10) {
        let (actual, warnings) = native(&twin);
        assert_eq!(actual, twin.expected, "{}", twin.name);
        assert!(
            warnings.iter().any(|warning| warning
                .contains("the enabled condition of fair action go expands into 1024 paths")),
            "{}: {warnings:?}",
            twin.name
        );
    }
}
