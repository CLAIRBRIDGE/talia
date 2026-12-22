use super::{observe, shadow};
use serde_json::Value;
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

const LOC: &str = "Loc family: the omitted actual means the instancing \
module's LOCAL definition; TLC's parser: clean (measured-roots.json); today's import: refused by the LOCAL guard";
const LOC_INSTANCE: &str = "LocInstance family: the omitted actual means the name a LOCAL INSTANCE brings in; \
Measured: TLC holds, one state, the historical translation gave a counterexample; today's import: refused";
const G3: &str = "g3 family: the omitted actual means E.a through the mixed public/LOCAL INSTANCE; \
Measured (renamed form for Round8G3): TLC holds, one state; today's import: refused";

const CHAIN: &str = "synonym chain: SANY and TLC 1.7.4 accept it (ChainOplus 6, ChainOplusRev 6, ChainOminus 5, ChainOdot 24, ChainOtimes 24); the old resolver refuses the second spelling";

const MEASURED_FAULTS: &[(&str, &str)] = &[
    ("semantic/precedence/ChainOplus.cfg", CHAIN),
    ("semantic/precedence/ChainOplusRev.cfg", CHAIN),
    ("semantic/precedence/ChainOminus.cfg", CHAIN),
    ("semantic/precedence/ChainOdot.cfg", CHAIN),
    ("semantic/precedence/ChainOtimes.cfg", CHAIN),
    ("Round3Loc.cfg", LOC),
    ("Round3LocNamed.cfg", LOC),
    ("Round3LocOperator.cfg", LOC),
    ("Round3LocLet.cfg", LOC),
    ("Round6LocalConstant.cfg", LOC),
    ("Round6LocalFunction.cfg", LOC),
    ("Round8G6Function.cfg", LOC),
    ("Round10Assume.cfg", LOC),
    (
        "Round6LocalUnused.cfg",
        "Loc family, unused control: the wrong binding is in a definition that no cfg root reaches; \
TLC's parser: clean (measured-roots.json); today's import: succeeds without reading it",
    ),
    (
        "semantic/instances/PrivateCopy/Loc.cfg",
        "Loc: measured: TLC holds, one state; the historical translation gave a counterexample",
    ),
    ("Round3LocInstance.cfg", LOC_INSTANCE),
    ("Round6LocalNamedInstance.cfg", LOC_INSTANCE),
    ("Round8G3.cfg", G3),
    ("semantic/instances/g3/R.cfg", G3),
    (
        "Round4N3.cfg",
        "n3 family: no actual exists for a; TLC's parser: Substitution missing for symbol a (measured-roots.json); \
today's import: succeeds (wrong acceptance)",
    ),
    (
        "semantic/instances/MissingActual/R.cfg",
        "n3: measured: TLC's parser reports the missing substitution",
    ),
    (
        "RefuseRealDiv.cfg",
        "outside the instance list: TLC's parser: Could not find declaration or definition of symbol '/' \
(measured-roots.json); today's import: refused (the operator /)",
    ),
    (
        "Round3BodyError.cfg",
        "outside the instance list: TLC's parser: Unknown operator: `Missing' (measured-roots.json); \
today's import: refused (unknown name Missing)",
    ),
    (
        "semantic/scope/DomainOrder/DomainOrder.cfg",
        "outside the instance list: TLC's parser: Unknown operator: `i' (measured with SANY, measured9.json); \
today's import: succeeds (wrong acceptance)",
    ),
    (
        "semantic/scope/ForwardUse/ForwardUse.cfg",
        "outside the instance list: TLC's parser: Unknown operator: `Later' (measured with SANY, measured9.json); \
today's import: succeeds (wrong acceptance)",
    ),
    (
        "Round5UnreachedInstance.cfg",
        "outside the instance list (r5 family): TLC's parser: File does not exist: Hidden.tla \
(measured-roots.json, unparsed); today's import: succeeds (wrong acceptance)",
    ),
    (
        "semantic/lookup/header/HeaderMismatch.cfg",
        "unmatched, not a difference: the graph refuses L.tla as module L (M4 file identity); MEASURED \
2026-11-16, TLC's parser (SANY 1.7.4) on HeaderMismatch.tla: File name 'L' does not match the name 'Other' of the \
top level module it contains.; today's import: succeeds (wrong acceptance)",
    ),
];

fn cfgs(folder: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            cfgs(&path, out);
        } else if path.extension().is_some_and(|e| e == "cfg") {
            out.push(path);
        }
    }
}

fn module_of(cfg: &Path) -> Option<PathBuf> {
    let stem = cfg.file_stem()?.to_str()?;
    let folder = cfg.parent()?;
    (1..=stem.len())
        .rev()
        .map(|n| folder.join(format!("{}.tla", &stem[..n])))
        .find(|p| p.is_file())
}

struct Outcome {
    loaded: bool,
    boundary_refused: bool,
    lines: Vec<String>,
    compared: usize,
    unmatched: usize,
    synthetic: usize,
    retained: usize,
    cfg: usize,
    no_definitions: bool,
}

fn assert_tlc_rejects(label: &str, tla: &Path, message: &str) {
    let case = super::measured_roots::case_of(tla)
        .unwrap_or_else(|| panic!("boundary refusal of an unmeasured module: {label}: {message}"));
    assert_eq!(
        case["clean"], false,
        "boundary refusal of a module that TLC accepts: {label}: {message}"
    );
    let text = message.split("\n(talia: ").next().unwrap();
    let relative = tla
        .strip_prefix(super::measured_roots::fixtures())
        .unwrap()
        .to_str()
        .unwrap();
    if let Some(fault) = super::measured_roots::unparsed_fault(relative, case, false, Some(message))
    {
        panic!("boundary refusal not of TLC's kind: {label}: {fault}");
    }
    let held = match case.get("unparsed").and_then(Value::as_str) {
        Some(_) => true,
        None => case["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["message"] == text),
    };
    assert!(
        held,
        "boundary refusal with a text that TLC does not give: {label}: {message}"
    );
}

fn run(label: &str, tla: &Path, cfg: &Path) -> Outcome {
    let (observation, result) = observe::capture(tla, cfg);
    let Ok(model) = result else {
        let refusal = result.err().unwrap();
        let g = super::checked::CheckedGraph::seal(tla);
        let boundary_refused = super::boundary::errors(&g)
            .first()
            .is_some_and(|(at, message)| *at == refusal.place && *message == refusal.message);
        if boundary_refused {
            eprintln!("SHADOW-BOUNDARY root={label} refusal={refusal}");
            assert_tlc_rejects(label, tla, &refusal.message);
        }
        return Outcome {
            loaded: false,
            boundary_refused,
            lines: Vec::new(),
            compared: 0,
            unmatched: 0,
            synthetic: 0,
            retained: 0,
            cfg: 0,
            no_definitions: true,
        };
    };
    let short = |(file, line, col): &(String, usize, usize)| {
        (
            file.rsplit('/').next().unwrap_or(file).to_string(),
            *line,
            *col,
        )
    };
    let hooks = shadow::OldHooks {
        substitutions: observation.substitutions.iter().map(short).collect(),
        recognized: observation
            .recognized
            .iter()
            .map(|(at, def)| (short(at), short(def)))
            .collect(),
        lifted: observation
            .lifted
            .iter()
            .map(|(at, captured)| (short(at), captured.clone()))
            .collect(),
        renamed: observation.renamed.clone(),
        cfg_replacements: model
            .cfg
            .constants
            .iter()
            .filter_map(|c| match c {
                crate::tla_input::cfg::Constant::Replace(from, to, _) => {
                    Some((from.clone(), to.clone()))
                }
                _ => None,
            })
            .chain(
                model
                    .cfg
                    .scoped
                    .iter()
                    .map(|(from, _, to, _)| (from.clone(), to.clone())),
            )
            .collect(),
    };
    let tables = match &observation.before_expansion {
        Some(s) => shadow::OldTables {
            defs: &s.defs,
            constants: &s.constants,
            variables: &s.variables,
            assumes: &s.assumes,
        },
        None => shadow::OldTables {
            defs: &model.defs,
            constants: &model.constants,
            variables: &model.variables,
            assumes: &model.assumes,
        },
    };
    let report = shadow::compare(&model.checked, &tables, &hooks);
    let mut lines = Vec::new();
    for d in &report.differences {
        lines.push(format!(
            "SHADOW-DIFFERENCE root={label} name={} place={}:{}:{} pass={:?} importer={}",
            d.name, d.place.0, d.place.1, d.place.2, d.pass, d.old
        ));
    }
    for (name, place, reason) in &report.synthetic {
        eprintln!(
            "SHADOW-SYNTHETIC root={label} name={name} place={}:{}:{} ({reason})",
            place.0, place.1, place.2
        );
    }
    for (name, place, reason) in &report.cfg {
        eprintln!(
            "SHADOW-CFG root={label} name={name} place={}:{}:{} ({reason})",
            place.0, place.1, place.2
        );
    }
    for (name, place, reason) in &report.retained {
        eprintln!(
            "SHADOW-RETAINED root={label} name={name} place={}:{}:{} ({reason})",
            place.0, place.1, place.2
        );
    }
    for (name, place, reason) in &report.unmatched {
        lines.push(format!(
            "SHADOW-UNMATCHED root={label} name={name} place={}:{}:{} ({reason})",
            place.0, place.1, place.2
        ));
    }
    Outcome {
        loaded: true,
        boundary_refused: false,
        lines,
        compared: report.compared,
        unmatched: report.unmatched.len(),
        synthetic: report.synthetic.len(),
        retained: report.retained.len(),
        cfg: report.cfg.len(),
        no_definitions: model.defs.is_empty(),
    }
}

#[test]
fn s23_shadow_all() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input");
    let mut files = Vec::new();
    cfgs(&root, &mut files);
    files.sort();
    let (mut loaded, mut refused, mut compared, mut unmatched) = (0, 0, 0, 0);
    let (mut synthetic, mut retained, mut cfg_renamed) = (0, 0, 0);
    let mut boundary = 0;
    let mut failures = Vec::new();
    let mut accepted = Vec::new();
    let mut used = BTreeSet::new();
    for cfg in &files {
        let Some(tla) = module_of(cfg) else { continue };
        let label = cfg
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let outcome = run(&label, &tla, cfg);
        if !outcome.loaded {
            refused += 1;
            if outcome.boundary_refused {
                boundary += 1;
                if let Some((root, measured)) = MEASURED_FAULTS.iter().find(|(r, _)| *r == label) {
                    used.insert(*root);
                    accepted.push(format!(
                        "SHADOW-NOW-REFUSED root={label} (the source boundary refuses it) [{measured}]"
                    ));
                }
            }
            continue;
        }
        loaded += 1;
        compared += outcome.compared;
        unmatched += outcome.unmatched;
        synthetic += outcome.synthetic;
        retained += outcome.retained;
        cfg_renamed += outcome.cfg;
        assert!(
            outcome.compared > 0 || outcome.no_definitions,
            "empty comparison: {label}"
        );
        match MEASURED_FAULTS.iter().find(|(root, _)| *root == label) {
            Some((root, measured)) if !outcome.lines.is_empty() => {
                used.insert(*root);
                accepted.extend(outcome.lines.iter().map(|l| format!("{l} [{measured}]")))
            }
            _ => failures.extend(outcome.lines),
        }
    }
    let mut corpus = 0;
    if let Some(examples) = crate::test_tools::tla_examples::specifications() {
        let roots: Vec<Value> = serde_json::from_str(include_str!(
            "../../../tests/fixtures/tla-input/semantic/measured-roots.json"
        ))
        .unwrap();
        let empty = std::env::temp_dir().join(format!("s23-shadow-{}.cfg", std::process::id()));
        fs::write(&empty, "").unwrap();
        let specs: BTreeSet<&str> = roots
            .iter()
            .filter_map(|r| r["root"].as_str()?.strip_prefix("corpus:"))
            .collect();
        for spec in specs {
            let tla = examples.join(spec);
            let same = tla.with_extension("cfg");
            let cfg = if same.is_file() { same } else { empty.clone() };
            let outcome = run(&format!("corpus:{spec}"), &tla, &cfg);
            assert!(outcome.loaded, "corpus spec no longer loads: {spec}");
            corpus += 1;
            compared += outcome.compared;
            unmatched += outcome.unmatched;
            synthetic += outcome.synthetic;
            retained += outcome.retained;
            cfg_renamed += outcome.cfg;
            assert!(outcome.compared > 0, "empty comparison: corpus:{spec}");
            failures.extend(outcome.lines);
        }
        assert_eq!(corpus, 80, "the 80 corpus specs that import today");
    }
    for line in &accepted {
        eprintln!("{line}");
    }
    eprintln!(
        "SHADOW: fixture invocations loaded={loaded} refused-by-old-loader={refused} (at the source boundary: {boundary}); corpus={corpus}; occurrences compared={compared}, unmatched={unmatched}, old rewrite nodes={synthetic}, in retained gaps={retained}, cfg-renamed={cfg_renamed}; accepted measured differences={}; failures={}",
        accepted.len(),
        failures.len()
    );
    for (root, _) in MEASURED_FAULTS {
        assert!(used.contains(root), "stale MEASURED_FAULTS entry: {root}");
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
