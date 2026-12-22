use super::tool_tlc::{Report, lean_verdict, run_engine, write_model};
use super::*;
use std::fs;

const TYPES: &str = "type P {\n  P1\n  P2\n  P3\n}\n";

#[derive(Clone, Copy, Debug)]
enum Body {
    Set,
    Flip,
}

impl Body {
    fn write(self, name: &str) -> String {
        match self {
            Body::Set => format!("{name}'[k] = 1"),
            Body::Flip => format!("{name}'[k] = 1 - {name}[k]"),
        }
    }
}

pub struct SymmetryModel {
    pub name: String,
    sources: Vec<(&'static str, String)>,
}

const SYMMETRIC_LINE: &str = "  symmetric ps\n";

fn starts_enabled(run: Run) -> &'static str {
    if matches!(run, Run::Takes | Run::KeepsEnabled) {
        "True"
    } else {
        "False"
    }
}

fn word(strength: Strength) -> &'static str {
    match strength {
        Strength::Weak => "fair",
        Strength::Strong => "strong fair",
    }
}

fn plain(strength: Strength, body: Body, run: Run) -> String {
    let (other, fair_other) = match run {
        Run::Takes => ("", ""),
        Run::NeverEnabled | Run::KeepsEnabled => ("    spin\n", "  fair spin\n"),
        Run::Toggles => ("    flip\n", "  fair flip\n"),
    };
    format!(
        "{TYPES}\nconst ps = P\n\nstate v[ps]: Int\nstate g: Bool\nstate c: Int\n\n\
         init {{\n  v |-> 0\n  g = {start}\n  c = 0\n}}\n\n\
         action t(k: P) {{ next {{ {write} }} }}\n\n\
         action gated(k: P) {{\n  require g\n  t(k)\n}}\n\n\
         action spin {{ next {{ c' = 1 - c }} }}\n\n\
         action flip {{ next {{ g' = !g }} }}\n\n\
         step {{\n  choose {{\n    choose k in ps {{ gated(k) }}\n{other}    next {{ }}\n  }}\n}}\n\n\
         temporal each {{ all k in ps {{ eventually {{ v[k] == 1 }} }} }}\n\n\
         temporal every {{ eventually {{ all k in ps {{ v[k] == 1 }} }} }}\n\n\
         temporal repeats {{ all k in ps {{ always {{ eventually {{ v[k] == 1 }} }} }} }}\n\n\
         spec main {{\n  {word} t\n{fair_other}{SYMMETRIC_LINE}}}\n",
        start = starts_enabled(run),
        write = body.write("v"),
        word = word(strength),
    )
}

fn refines(strength: Strength, body: Body, run: Run) -> Vec<(&'static str, String)> {
    let start = starts_enabled(run);
    let abstract_module = format!(
        "use types *\n\nparam ps: Set(P)\n\nstate v[ps]: Int\nstate g: Bool\n\n\
         init {{\n  v |-> 0\n  g = {start}\n}}\n\n\
         pub action t(k: P) {{ next {{ {write} }} }}\n\n\
         pub action gated(k: P) {{\n  require g\n  t(k)\n}}\n\n\
         pub action flip {{ next {{ g' = !g }} }}\n\n\
         step {{\n  choose {{\n    choose k in ps {{ gated(k) }}\n    flip\n  }}\n}}\n\n\
         spec main {{\n  {word} t\n}}\n",
        write = body.write("v"),
        word = word(strength),
    );
    let (action, step, fair) = match run {
        Run::Takes => (
            format!("action move(k: P) {{ next {{ {} }} }}\n", body.write("a_v")),
            "choose k in ps { move(k) }",
            "move",
        ),
        Run::NeverEnabled | Run::KeepsEnabled => (
            "action spin { next { c' = 1 - c } }\n".to_string(),
            "spin",
            "spin",
        ),
        Run::Toggles => (
            "action flip_g { next { a_g' = !a_g } }\n".to_string(),
            "flip_g",
            "flip_g",
        ),
    };
    let model = format!(
        "use types *\nuse abs\n\nparam ps: Set(P)\n\nstate a_v[ps]: Int\nstate a_g: Bool\nstate c: Int\n\n\
         inst a = abs(ps = ps) maps {{\n  v = a_v\n  g = a_g\n}}\n\n\
         init {{\n  a_v |-> 0\n  a_g = {start}\n  c = 0\n}}\n\n\
         {action}\nstep {{ {step} }}\n\n\
         scenario s {{ ps = {{P1, P2, P3}} }}\n\n\
         spec main {{\n  fair {fair}\n  refines a\n{SYMMETRIC_LINE}  run s\n}}\n"
    );
    vec![
        ("types.tal", TYPES.to_string()),
        ("abs.tal", abstract_module),
        ("model.tal", model),
    ]
}

fn pass(fair: &str) -> String {
    format!(
        "{TYPES}\nconst ps = P\n\nstate who: Option(P)\n\ninit {{ who = None }}\n\n\
         action pass(k: P) {{\n  require who != Some(k)\n  next {{ who' = Some(k) }}\n}}\n\n\
         step {{ choose k in ps {{ pass(k) }} }}\n\n\
         temporal visits {{ all k in ps {{ always {{ eventually {{ who == Some(k) }} }} }} }}\n\n\
         temporal settles {{ all k in ps {{ eventually {{ always {{ who == Some(k) }} }} }} }}\n\n\
         spec main {{\n{fair}{SYMMETRIC_LINE}}}\n"
    )
}

pub fn symmetry_models() -> Vec<SymmetryModel> {
    let mut models = Vec::new();
    for strength in [Strength::Weak, Strength::Strong] {
        for body in [Body::Set, Body::Flip] {
            for run in [
                Run::Takes,
                Run::NeverEnabled,
                Run::KeepsEnabled,
                Run::Toggles,
            ] {
                models.push(SymmetryModel {
                    name: format!("sym-plain-{strength:?}-{body:?}-{run:?}"),
                    sources: vec![("model.tal", plain(strength, body, run))],
                });
                models.push(SymmetryModel {
                    name: format!("sym-refines-{strength:?}-{body:?}-{run:?}"),
                    sources: refines(strength, body, run),
                });
            }
        }
    }
    for (name, fair) in [
        ("weak", "  fair pass\n"),
        ("strong", "  strong fair pass\n"),
        ("no-fair", ""),
    ] {
        models.push(SymmetryModel {
            name: format!("sym-pass-{name}"),
            sources: vec![("model.tal", pass(fair))],
        });
    }
    models
}

pub fn known_order_faults() -> Vec<SymmetryModel> {
    let model = |name: &str, property: &str| SymmetryModel {
        name: format!("sym-order-{name}"),
        sources: vec![(
            "model.tal",
            format!(
                "{TYPES}\nconst ps = {{P1, P2, P3}}\n\nstate owner: Option(P)\n\n\
                 init {{ owner = None }}\n\n\
                 action take(w: P) {{\n  require owner == None\n  next {{ owner' = Some(w) }}\n}}\n\n\
                 step {{\n  choose {{\n    choose w in ps {{ take(w) }}\n    next {{ }}\n  }}\n}}\n\n\
                 {property}\n\nspec main {{\n{SYMMETRIC_LINE}}}\n"
            ),
        )],
    };
    vec![
        model("max", "invariant not_max { owner != Some(set.max(ps)) }"),
        model(
            "min",
            "invariant only_min { owner == None || owner == Some(set.min(ps)) }",
        ),
        model(
            "to-list",
            "invariant only_first { owner == None || owner == Some(set.to_list(ps)[0]) }",
        ),
        model(
            "max-temporal",
            "temporal never_max { always { owner != Some(set.max(ps)) } }",
        ),
    ]
}

fn both_forms(model: &SymmetryModel, root: &std::path::Path) -> (Report, Report) {
    let form = |suffix: &str, keep: bool| {
        let sources = model
            .sources
            .iter()
            .map(|(file, text)| {
                let text = if keep {
                    text.clone()
                } else {
                    text.replace(SYMMETRIC_LINE, "")
                };
                (*file, text)
            })
            .collect();
        let directory = write_model(
            root,
            &Model {
                name: format!("{}-{suffix}", model.name),
                sources,
                expected: "",
            },
        );
        run_engine(&directory, "native")
    };
    (form("with", true), form("without", false))
}

fn same_result(with: &Report, without: &Report) -> bool {
    with.failure.is_none()
        && without.failure.is_none()
        && with.code == without.code
        && with.jobs == without.jobs
}

fn temp_root(name: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!("talia-{name}-{}", std::process::id()))
}

#[test]
fn native_gives_one_result_with_and_without_symmetric() {
    let root = temp_root("fair-symmetry");
    let mut differences = Vec::new();
    let models = symmetry_models();
    for model in &models {
        let (with, without) = both_forms(model, &root);
        for (property, result) in &without.jobs {
            let row = format!("{}/{property}", model.name);
            if lean_verdict(&row).is_some_and(|lean| lean != result) {
                differences.push(format!(
                    "{row}: native {result}, Lean {:?}",
                    lean_verdict(&row)
                ));
            }
        }
        if !same_result(&with, &without) {
            differences.push(format!(
                "{}: with {:?} {:?} {:?}, without {:?} {:?} {:?}",
                model.name,
                with.code,
                with.jobs,
                with.failure,
                without.code,
                without.jobs,
                without.failure
            ));
        }
    }
    let _ = fs::remove_dir_all(&root);
    assert!(
        differences.is_empty(),
        "{} of {} models differ:\n{}",
        differences.len(),
        models.len(),
        differences.join("\n")
    );
}

#[test]
fn the_symmetry_axis_catches_value_order_under_symmetric() {
    let root = temp_root("fair-symmetry-order");
    let mut missed = Vec::new();
    for model in &known_order_faults() {
        let (with, without) = both_forms(model, &root);
        assert!(
            without.failure.is_none(),
            "{}: {:?}",
            model.name,
            without.failure
        );
        if with.failure.is_none() && with.jobs == without.jobs {
            missed.push(model.name.clone());
        }
    }
    let _ = fs::remove_dir_all(&root);
    assert!(missed.is_empty(), "the axis did not catch: {missed:?}");
}
