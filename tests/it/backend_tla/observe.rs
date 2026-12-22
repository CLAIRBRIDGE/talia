use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use talia::{backend, check, modules, observe};

mod profile;
mod switches;
mod tool_z3;

fn profile_models() -> &'static [&'static str] {
    profile::MODELS
}

pub(super) fn corpus() -> Vec<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut found = vec![];
    let mut pending = vec![
        root.join("examples/public/ports"),
        root.join("tests/fixtures"),
    ];
    while let Some(folder) = pending.pop() {
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|extension| extension == "tal") {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

pub(super) fn checked(path: &Path) -> Option<check::Checked> {
    let provider = modules::DiskProvider::new(path).ok()?;
    let project = modules::load(&provider, provider.entry()).ok()?;
    check::check_with_names(project.declarations, project.names).ok()
}

pub(super) fn text(build: &talia::artifact::Build) -> String {
    format!("{}\n{:?}", emitted(build), build.unforced)
}

pub(super) fn emitted(build: &talia::artifact::Build) -> String {
    let mut out = build.source.clone();
    for (name, module) in &build.modules {
        out.push_str(&format!("\n==== {name}\n{module}"));
    }
    for job in &build.jobs {
        out.push_str(&format!("\n==== {}\n{}\n{job:?}", job.name, job.config));
    }
    out.push_str(&build.manifest_with_sources(&[]));
    out.push_str(&format!("\n{:?}", build.mappings));
    out
}

type Way = (&'static str, bool, backend::EmitterFacts, bool);

const WAYS: &[Way] = &[
    ("tlc", false, backend::EmitterFacts::Off, false),
    ("tlc-facts", false, backend::EmitterFacts::Facts, false),
    ("tlc-strict", false, backend::EmitterFacts::Off, true),
    (
        "tlc-no-proofs",
        false,
        backend::EmitterFacts::NoProofs,
        false,
    ),
    ("apalache", true, backend::EmitterFacts::Off, false),
];

fn compiled(checked: &check::Checked, way: &Way) -> Option<backend::Compilation> {
    let (_, apalache, mode, strict_tla) = *way;
    let options = backend::CompileOptions {
        tla_passes: backend::TlaPasses::for_mode(mode),
        strict_tla,
        ..Default::default()
    };
    if apalache {
        backend::compile_apalache_with_options(checked, "Model", None, options).ok()
    } else {
        backend::compile_with_options(checked, "Model", options).ok()
    }
}

fn compiled_observed(
    checked: &check::Checked,
    way: &Way,
) -> (Option<backend::Compilation>, observe::Session) {
    let session = observe::begin(true, true);
    let compilation = compiled(checked, way);
    observe::end();
    (compilation, session)
}

fn check_log(
    path: &Path,
    compilation: &backend::Compilation,
    rules: &mut BTreeMap<String, usize>,
    gaps: &mut Vec<String>,
) {
    let module = &compilation.target;
    let log = module.rewrites.as_ref().expect("a session asks for a log");
    for check in &log.checks {
        if !check.unexplained.is_empty() {
            gaps.push(format!(
                "{}: pass {} run {} has changes that no entry explains: {:?}",
                path.display(),
                check.pass,
                check.run,
                check.unexplained
            ));
        }
    }
    let ledger = log
        .entries
        .iter()
        .filter(|entry| entry.ledger.is_some())
        .map(|entry| (entry.rule, entry.ledger.unwrap(), entry.origin.clone()))
        .collect::<Vec<_>>();
    let expected = module
        .ledger
        .entries
        .iter()
        .map(|fact| (fact.rule, fact.class, fact.origin.clone()))
        .collect::<Vec<_>>();
    assert!(
        ledger == expected,
        "{}: the ledger is not the view of the log",
        path.display()
    );
    for entry in &log.entries {
        let name = match backend::rewrites::table_name(entry.rule) {
            Some(table) => format!("{} ({table})", entry.rule),
            None => format!("{} (no table name)", entry.rule),
        };
        *rules.entry(name).or_default() += 1;
    }
}

const REQUIRED: &[&str] = &[
    "inline-state-args",
    "constant-hoist",
    "membership",
    "type-membership",
    "lex-leq",
    "let-share",
    "force-once",
    "boolean-case",
    "known-tag",
    "let-name",
    "let-dead",
    "let-one-use",
    "let-alias",
    "dominated-check",
    "proved-override",
    "range-value",
    "range-write",
    "range-force",
    "range-entries",
    "above-binder",
    "slice-bound",
    "pass-through",
    "type-ok-range",
    "fixed-read-key",
    "fixed-update-key",
    "fixed-state-key",
    "fixed-state-path",
    "distinct-paths",
    "distinct-keys",
    "nonempty-list",
    "list-index",
    "implied-domain",
    "pick-guards",
    "pick-filters",
    "type-ok-domain",
    "proved-domain",
    "strict-args",
];

fn strict_rules(rules: &mut BTreeMap<String, usize>) {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/observe/strict_rules.tal");
    let checked = checked(&path).expect("the model checks");
    let options = backend::CompileOptions {
        strict_tla: true,
        ..Default::default()
    };
    let off = backend::compile_with_options(&checked, "Model", options).unwrap();
    let _session = observe::begin(false, true);
    let on = backend::compile_with_options(&checked, "Model", options).unwrap();
    observe::end();
    assert_eq!(text(&off.artifacts), text(&on.artifacts));
    let mut gaps = vec![];
    check_log(&path, &on, rules, &mut gaps);
    assert!(gaps.is_empty(), "{gaps:?}");
}

#[test]
fn the_text_is_the_same_with_the_session_on_and_the_log_is_complete() {
    let mut sources = 0;
    let mut compared = BTreeMap::<&str, usize>::new();
    let mut rules = BTreeMap::new();
    let mut checks = BTreeMap::<String, usize>::new();
    let mut skipped = 0;
    let mut gaps = vec![];
    for path in corpus() {
        let Some(checked) = checked(&path) else {
            skipped += 1;
            continue;
        };
        sources += 1;
        for way in WAYS {
            let name = way.0;
            let off = compiled(&checked, way);
            let (on, _session) = compiled_observed(&checked, way);
            match (&off, &on) {
                (None, None) => continue,
                (Some(off), Some(on)) => {
                    assert!(off.target.rewrites.is_none(), "no session, no log");
                    assert_eq!(
                        text(&off.artifacts),
                        text(&on.artifacts),
                        "{}: {name} text changed with the session on",
                        path.display()
                    );
                    let mut other = BTreeMap::new();
                    let counted = if name == "tlc" {
                        &mut rules
                    } else {
                        &mut other
                    };
                    check_log(&path, on, counted, &mut gaps);
                    for check in &on.target.rewrites.as_ref().unwrap().checks {
                        *checks.entry(format!("{name} {}", check.pass)).or_default() += 1;
                    }
                    *compared.entry(name).or_default() += 1;
                }
                _ => panic!("{}: {name} compiles only on one side", path.display()),
            }
        }
    }
    eprintln!("observe corpus: {sources} sources, {skipped} do not load or check");
    eprintln!("observe texts compared: {compared:?}");
    eprintln!("observe pass checks: {checks:?}");
    for (rule, count) in &rules {
        eprintln!("observe rule: {rule}: {count}");
    }
    assert!(compared["tlc"] > 400, "the corpus shrank: {compared:?}");
    strict_rules(&mut rules);
    let missing = REQUIRED
        .iter()
        .filter(|rule| {
            !rules
                .keys()
                .any(|name| name.split(' ').next() == Some(**rule))
        })
        .collect::<Vec<_>>();
    assert!(missing.is_empty(), "no model applies: {missing:?}");
    assert!(gaps.is_empty(), "{} gaps:\n{}", gaps.len(), gaps.join("\n"));
}
