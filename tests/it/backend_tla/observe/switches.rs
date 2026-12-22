use super::{checked, corpus, emitted};
use std::collections::BTreeMap;
use talia::backend::{self, TlaPasses, rewrites::Entry};
use talia::observe;

type Fired = fn(&Entry) -> bool;

fn switches() -> Vec<(&'static str, TlaPasses, Fired)> {
    let on = TlaPasses::default();
    vec![
        (
            "constant_hoist",
            TlaPasses {
                constant_hoist: false,
                ..on
            },
            |entry| entry.rule == "constant-hoist",
        ),
        (
            "membership",
            TlaPasses {
                membership: false,
                ..on
            },
            |entry| matches!(entry.rule, "membership" | "type-membership"),
        ),
        (
            "let_share",
            TlaPasses {
                let_share: false,
                ..on
            },
            |entry| matches!(entry.pass, "let-share-quantifiers" | "above-binders"),
        ),
        (
            "inline_state_args",
            TlaPasses {
                inline_state_args: false,
                ..on
            },
            |entry| entry.rule == "inline-state-args",
        ),
        (
            "simplify",
            TlaPasses {
                simplify: false,
                ..on
            },
            |entry| entry.pass == "simplify",
        ),
        (
            "range_proof",
            TlaPasses {
                range_proof: false,
                ..on
            },
            |entry| {
                matches!(
                    entry.rule,
                    "range-value"
                        | "range-write"
                        | "range-entries"
                        | "type-ok-range"
                        | "range-force"
                )
            },
        ),
        ("none", none(), |_| true),
        ("no_proofs", TlaPasses::no_proofs(), |_| true),
    ]
}

fn none() -> TlaPasses {
    TlaPasses {
        constant_hoist: false,
        membership: false,
        let_share: false,
        inline_state_args: false,
        simplify: false,
        range_proof: false,
        facts: backend::EmitterFacts::Off,
        unions_by_type: false,
    }
}

fn compile(checked: &talia::check::Checked, passes: TlaPasses) -> Option<backend::Compilation> {
    let options = backend::CompileOptions {
        tla_passes: passes,
        ..Default::default()
    };
    backend::compile_with_options(checked, "Model", options).ok()
}

#[test]
fn a_module_with_no_entry_of_a_switch_has_the_same_text_with_it_off() {
    let mut compared = BTreeMap::<&str, usize>::new();
    let mut fired = BTreeMap::<&str, usize>::new();
    let mut failures = vec![];
    let mut warnings = BTreeMap::<&str, usize>::new();
    for path in corpus() {
        let Some(checked) = checked(&path) else {
            continue;
        };
        let _session = observe::begin(false, true);
        let logged = compile(&checked, TlaPasses::default());
        observe::end();
        let Some(logged) = logged else {
            continue;
        };
        let entries = &logged.target.rewrites.as_ref().unwrap().entries;
        for (name, passes, rule) in switches() {
            if entries.iter().any(rule) {
                *fired.entry(name).or_default() += 1;
                continue;
            }
            let off = compile(&checked, passes).expect("the text with a switch off compiles");
            let (on, off_text) = (emitted(&logged.artifacts), emitted(&off.artifacts));
            if on != off_text {
                let first = on.lines().zip(off_text.lines()).find(|(a, b)| a != b);
                failures.push(format!("{}: {name}: first line {first:?}", path.display()));
            }
            if logged.artifacts.unforced != off.artifacts.unforced {
                *warnings.entry(name).or_default() += 1;
                if name != "no_proofs" {
                    failures.push(format!("{}: {name}: the warnings differ", path.display()));
                }
            }
            *compared.entry(name).or_default() += 1;
        }
    }
    eprintln!("observe switches: modules with no entry, compared: {compared:?}");
    eprintln!("observe switches: modules with an entry: {fired:?}");
    eprintln!("observe switches: the unforced warnings differ, no entry: {warnings:?}");
    assert!(
        failures.is_empty(),
        "{} modules have no entry of a switch, and the text or the warnings change with it off:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
