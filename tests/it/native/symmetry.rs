use crate::support;

use std::{collections::BTreeMap, path::PathBuf, process::Command};
use talia::{backend, check, explore, modules, parser};

fn compile_fixture(name: &str, module: &str) -> (talia::check::Checked, backend::Compilation) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join(format!("tests/fixtures/symmetry/{name}.tal"));
    let source = std::fs::read_to_string(&path).unwrap();
    let declarations = parser::parse(path.to_str().unwrap(), &source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, module).unwrap();
    (checked, compilation)
}

fn compiled() -> (talia::check::Checked, backend::Compilation) {
    compile_fixture("paxos-shaped", "SymmetryPaxos")
}

fn compile_project(
    files: &[(&str, &str)],
    entry: &str,
    module: &str,
) -> Result<(talia::check::Checked, backend::Compilation), talia::ast::Diagnostic> {
    let provider = modules::FileMapProvider::new(
        files
            .iter()
            .map(|(name, source)| ((*name).to_string(), (*source).to_string()))
            .collect::<BTreeMap<_, _>>(),
    )
    .unwrap();
    let loaded = modules::load(&provider, entry)?;
    let checked = check::check_with_names(loaded.declarations, loaded.names)?;
    let compilation = backend::compile(&checked, module)?;
    Ok((checked, compilation))
}

#[test]
fn parameterized_message_payloads_follow_enum_symmetry_and_none_stays_fixed() {
    let path = "tests/fixtures/contracts/echo_parent_option.tal";
    let source = std::fs::read_to_string(path).unwrap();
    let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "SymmetryOption").unwrap();
    assert!(
        compilation
            .artifacts
            .source
            .contains("Permutations(def_nodes)")
    );
    assert!(compilation.artifacts.source.contains("__Some"));
    assert!(compilation.artifacts.source.contains("__None"));
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
    assert!(report.jobs.iter().all(|job| {
        job.symmetry
            .as_ref()
            .is_some_and(|symmetry| symmetry.group_size == 6)
    }));
}

fn check_error(source: &str) -> String {
    let declarations = parser::parse("symmetry-error.tal", source).unwrap();
    match check::check(declarations) {
        Ok(_) => panic!("expected symmetry validity error"),
        Err(error) => error.to_string(),
    }
}

#[test]
fn planner_emits_tlc_model_values_and_safety_symmetry_only() {
    let (checked, compilation) = compiled();
    let source = &compilation.artifacts.source;
    for value in [
        "Acceptor_A1",
        "Acceptor_A2",
        "Acceptor_A3",
        "Value_V1",
        "Value_V2",
        "Value_NoValue",
    ] {
        assert!(source.contains(value), "missing {value}\n{source}");
    }
    assert!(source.contains("Permutations(v_acceptors)"));
    assert!(source.contains("Permutations(def_values)"));

    for job in &compilation.artifacts.jobs {
        let symmetry = job.symmetry.as_ref().unwrap();
        assert_eq!(symmetry.group_size, 12);
        if job.kind == "temporal" {
            assert!(!job.config.contains("SYMMETRY"));
            assert_eq!(
                symmetry.not_applied.as_deref(),
                Some("not applied: temporal property")
            );
        } else {
            assert!(job.config.contains("SYMMETRY TaliaSymmetry_b1"));
            assert!(symmetry.applied);
        }
    }

    let apalache = backend::compile_apalache(&checked, "SymmetryPaxos", Some(1)).unwrap();
    assert!(
        !apalache
            .artifacts
            .source
            .contains("CONSTANTS\n\\* @type: Acceptor;\nAcceptor_A1")
    );
    assert!(apalache.artifacts.source.contains("\"Acceptor.A1\""));
    assert!(
        apalache
            .artifacts
            .jobs
            .iter()
            .all(|job| !job.config.contains("SYMMETRY"))
    );
    for job in &apalache.artifacts.jobs {
        let symmetry = job.symmetry.as_ref().unwrap();
        assert!(!symmetry.applied);
        assert_eq!(
            symmetry.not_applied.as_deref(),
            Some(if job.kind == "temporal" {
                "not applied: temporal property"
            } else {
                "not applied: engine"
            })
        );
    }
}

#[test]
fn native_reports_safety_orbits_and_temporal_annotated_quotient() {
    let (checked, compilation) = compiled();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for job in &report.jobs {
        let symmetry = job.symmetry.as_ref().unwrap();
        assert_eq!(symmetry.group_size, 12);
        if job.kind == "temporal" {
            assert_eq!(job.states, Some(1));
            assert_eq!(symmetry.not_applied, None);
            assert_eq!(symmetry.orbits, Some(1));
            assert!(symmetry.annotated_quotient);
        } else {
            assert_eq!(job.states, Some(1), "{job:#?}");
            assert_eq!(symmetry.orbits, Some(1));
            assert_eq!(symmetry.not_applied, None);
        }
        assert!(job.matched, "{job:#?}");
    }
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    assert_eq!(json["jobs"][0]["symmetry"]["group_size"], 12);
    assert_eq!(json["jobs"][0]["symmetry"]["orbits"], 1);
    let human = report.human();
    assert!(human.contains("symmetry: orbits (group size 12, 1 orbits)"));
    assert!(
        human.contains("symmetry: Emerson and Sistla annotated quotient (group size 12, 1 orbits)")
    );
}

#[test]
fn annotated_quotient_matches_unreduced_weak_and_strong_fairness() {
    let (checked, compilation) = compile_fixture("temporal-fairness", "TemporalFairSymmetry");
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for property in ["everyone_served", "each_is_eventually_served", "impossible"] {
        for strength in ["weak", "strong"] {
            let plain = report
                .jobs
                .iter()
                .find(|job| job.spec == format!("plain_{strength}") && job.property == property)
                .unwrap();
            let quotient = report
                .jobs
                .iter()
                .find(|job| job.spec == format!("quotient_{strength}") && job.property == property)
                .unwrap();
            assert_eq!(quotient.actual, plain.actual, "{property} / {strength}");
            assert!(plain.matched, "{plain:#?}");
            assert!(quotient.matched, "{quotient:#?}");
            assert!(plain.states.unwrap() > quotient.states.unwrap());
            let symmetry = quotient.symmetry.as_ref().unwrap();
            assert!(symmetry.annotated_quotient);
            assert_eq!(symmetry.orbits, quotient.states);
            if property == "impossible" {
                assert!(matches!(
                    quotient.trace.as_ref().and_then(|trace| trace.end.as_ref()),
                    Some(talia::trace::TraceEnd::Loop { .. })
                ));
            }
        }
    }
    for strength in ["weak", "strong"] {
        let plain = report
            .jobs
            .iter()
            .find(|job| {
                job.spec == format!("plain_{strength}")
                    && job.property == "some_is_eventually_served"
            })
            .unwrap();
        let unsupported = report
            .jobs
            .iter()
            .find(|job| {
                job.spec == format!("quotient_{strength}")
                    && job.property == "some_is_eventually_served"
            })
            .unwrap();
        assert_eq!(unsupported.actual, plain.actual);
        assert_eq!(unsupported.states, plain.states);
        assert_eq!(
            unsupported
                .symmetry
                .as_ref()
                .and_then(|symmetry| symmetry.not_applied.as_deref()),
            Some("the property quantifies over processes other than with one outer all")
        );
    }
}

#[test]
fn non_outer_all_property_reports_the_first_symmetric_set_exactly() {
    let (checked, compilation) = compile_fixture("temporal-fairness", "TemporalFairSymmetry");
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .iter()
        .find(|job| job.spec == "quotient_weak" && job.property == "some_is_eventually_served")
        .unwrap();
    let reason = "the property quantifies over processes other than with one outer all";
    assert_eq!(
        job.symmetry.as_ref().unwrap().not_applied.as_deref(),
        Some(reason)
    );
    assert!(
        report
            .human()
            .contains(&format!("symmetry not applied: {reason} (group size 6)"))
    );
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    let json_job = json["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| {
            job["spec"] == "quotient_weak" && job["property"] == "some_is_eventually_served"
        })
        .unwrap();
    assert_eq!(json_job["symmetry"]["not_applied"], reason);
}

#[test]
fn multi_index_fairness_reports_the_first_action_exactly() {
    let source = r#"
use talia:channel

type Worker {
  W1
  W2
  W3
}

const workers = Worker

inst nodes[node in Worker] = channel(msg = Worker, cap = 1)

step {
  choose node in workers {
    choose message in workers {
      nodes[node].send(message)
    }
  }
}

temporal impossible { eventually { False } }

spec main {
  fair nodes[node].send
  symmetric workers
  expect Counterexample for impossible
}
"#;
    let (checked, compilation) = compile_project(
        &[("multi-fairness.tal", source)],
        "multi-fairness.tal",
        "MultiFairness",
    )
    .unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "impossible")
        .unwrap();
    let reason = "fair nodes[node].send is not indexed by one symmetric parameter";
    assert_eq!(
        job.symmetry.as_ref().unwrap().not_applied.as_deref(),
        Some(reason)
    );
    assert!(
        report
            .human()
            .contains(&format!("symmetry not applied: {reason} (group size 6)"))
    );
    let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
    let json_job = json["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "impossible")
        .unwrap();
    assert_eq!(json_job["symmetry"]["not_applied"], reason);
}

#[test]
fn refinement_fairness_annotated_quotient_agrees_and_lifts_counterexample() {
    let concrete = r#"
use abstract

type Worker {
  W1
  W2
}

const workers = Worker
param initially_ready: Bool

state owner: Worker
state ready: Bool

init {
  choose worker in workers { owner = worker }
  ready = initially_ready
}

action swap(worker: Worker) {
  require worker != owner
  next { owner' = worker }
}

inst target = abstract(initially_ready = initially_ready) maps {
  ready = ready
}

step { choose worker in workers { swap(worker) } }

spec plain {
  fair swap
  refines target
  run holds, fails
}

spec quotient {
  fair swap
  refines target
  symmetric workers
  run holds, fails
}

scenario holds { initially_ready = False }
scenario fails { initially_ready = True }
"#;
    let abstract_model = r#"
param initially_ready: Bool

state ready: Bool

init { ready = initially_ready }

action finish {
  require ready
  next { ready' = False }
}

step { finish }

spec behavior { fair finish }
"#;
    let (checked, compilation) = compile_project(
        &[("concrete.tal", concrete), ("abstract.tal", abstract_model)],
        "concrete.tal",
        "RefinementFairSymmetry",
    )
    .unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for scenario in ["holds", "fails"] {
        let plain = report
            .jobs
            .iter()
            .find(|job| {
                job.kind == "refinement_fairness" && job.spec == "plain" && job.scenario == scenario
            })
            .unwrap();
        let quotient = report
            .jobs
            .iter()
            .find(|job| {
                job.kind == "refinement_fairness"
                    && job.spec == "quotient"
                    && job.scenario == scenario
            })
            .unwrap();
        assert_eq!(quotient.actual, plain.actual, "{scenario}");
        assert!(plain.states.unwrap() > quotient.states.unwrap());
        let symmetry = quotient.symmetry.as_ref().unwrap();
        assert!(symmetry.annotated_quotient);
        assert_eq!(symmetry.orbits, quotient.states);
        if scenario == "holds" {
            assert_eq!(quotient.actual, talia::trace::Actual::Holds);
        } else {
            assert_eq!(quotient.actual, talia::trace::Actual::Counterexample);
            let trace = quotient.trace.as_ref().expect("lifted fairness lasso");
            assert!(
                matches!(
                    trace.end,
                    Some(talia::trace::TraceEnd::Loop { .. })
                        | Some(talia::trace::TraceEnd::Stuttering { .. })
                ),
                "{trace:#?}"
            );
            assert!(
                trace.steps.iter().any(|step| step.action.name == "swap"),
                "the decoded prefix must replay the quotient edge: {trace:#?}"
            );
            assert!(trace.steps.iter().all(|step| step.mapped.is_some()));
        }
    }
}

#[test]
fn annotated_quotient_fixes_the_classic_plain_orbit_fairness_answer() {
    let (checked, compilation) = compile_fixture("plain-orbit-wrong", "PlainOrbitWrong");
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let plain = report
        .jobs
        .iter()
        .find(|job| job.spec == "plain" && job.property == "impossible")
        .unwrap();
    let quotient = report
        .jobs
        .iter()
        .find(|job| job.spec == "quotient" && job.property == "impossible")
        .unwrap();
    assert_eq!(plain.actual, talia::trace::Actual::Counterexample);
    assert_eq!(quotient.actual, plain.actual);
    assert_eq!(plain.states, Some(4));
    assert_eq!(quotient.states, Some(2));
    assert!(quotient.symmetry.as_ref().unwrap().annotated_quotient);
    assert!(matches!(
        quotient.trace.as_ref().and_then(|trace| trace.end.as_ref()),
        Some(talia::trace::TraceEnd::Loop { .. })
    ));

    let fingerprint = explore::check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &explore::Options {
            fingerprint: true,
            workers: 2,
            ..explore::Options::default()
        },
        false,
    );
    let quotient = fingerprint
        .jobs
        .iter()
        .find(|job| job.spec == "quotient" && job.property == "impossible")
        .unwrap();
    assert_eq!(quotient.actual, talia::trace::Actual::Counterexample);
    assert_eq!(quotient.states, Some(2));
    assert!(matches!(
        quotient.trace.as_ref().and_then(|trace| trace.end.as_ref()),
        Some(talia::trace::TraceEnd::Loop { .. })
    ));
}

#[test]
fn validity_allows_invariant_constants_and_rejects_named_members() {
    let (_, compilation) = compiled();
    assert!(compilation.artifacts.source.contains("def_quorums"));

    let error = check_error(
        r#"
type Acceptor {
  A1
  A2
}
const acceptors = set.of(A1, A2)
const leader = A1
state owner: Acceptor
init { owner = leader }
step { next { owner' = owner } }
spec main { symmetric acceptors }
"#,
    );
    assert!(error.contains(
        "symmetric acceptors: A1 is named here, and a permutation of acceptors changes this expression"
    ));
    assert!(error.contains("remove acceptors from symmetric in spec main"));

    let error = check_error(
        r#"
type Acceptor {
  A1
  A2
}
const acceptors = set.of(A1, A2)
state owner: Acceptor
init { choose a in acceptors { owner = a } }
step { next { owner' = owner } }
invariant first { owner == A1 }
spec main { symmetric acceptors }
"#,
    );
    assert!(error.contains("symmetric acceptors: A1 is named here"));

    let error = check_error(
        r#"
type Acceptor {
  A1
  A2
}
const acceptors = set.of(A1, A2)
state owner: Acceptor
init { choose a in acceptors { owner = a } }
action stay {
  assert first { owner == A1 }
  next { owner' = owner }
}
step { stay }
spec main { symmetric acceptors }
"#,
    );
    assert!(error.contains("symmetric acceptors: A1 is named here"));
}

#[test]
fn validity_checks_refinement_maps_and_mapped_abstract_fairness() {
    let map_error = match compile_project(
        &[
            (
                "concrete.tal",
                r#"
use abstract

type Worker {
  W1
  W2
}

const workers = Worker
state owner: Worker

init { choose worker in workers { owner = worker } }

inst target = abstract() maps {
  selected = owner == W1
}

step { next {} }

spec main {
  refines target
  symmetric workers
}
"#,
            ),
            (
                "abstract.tal",
                r#"
state selected: Bool
init { selected = False }
step { next {} }
spec behavior {}
"#,
            ),
        ],
        "concrete.tal",
        "MapSymmetryError",
    ) {
        Ok(_) => panic!("expected mapped-state symmetry error"),
        Err(error) => error.to_string(),
    };
    assert!(
        map_error.contains("symmetric workers: W1 is named here"),
        "{map_error}"
    );
    assert!(map_error.contains("concrete.tal:15:"), "{map_error}");

    let fairness_error = match compile_project(
        &[
            (
                "concrete.tal",
                r#"
use abstract

type Worker {
  W1
  W2
}

const workers = Worker
state owner: Worker
state flag: Bool

init {
  choose worker in workers { owner = worker }
  flag = False
}

inst target = abstract(worker = Worker, favorite = W1) maps {
  flag = flag
}

step { next {} }

spec main {
  refines target
  symmetric workers
}
"#,
            ),
            (
                "abstract.tal",
                r#"
param worker: Type
param favorite: worker

state flag: Bool
init { flag = False }

action finish(value: worker) {
  require flag
  next { flag' = False }
}

step { finish(favorite) }
spec behavior { fair finish(favorite) }
"#,
            ),
        ],
        "concrete.tal",
        "FairnessSymmetryError",
    ) {
        Ok(_) => panic!("expected mapped-fairness symmetry error"),
        Err(error) => error.to_string(),
    };
    assert!(
        fairness_error.contains("symmetric workers: W1 is named here"),
        "{fairness_error}"
    );
    assert!(
        fairness_error.contains("concrete.tal:18:"),
        "{fairness_error}"
    );
}

#[test]
fn validity_checks_disjointness_group_limit_and_pick() {
    let disjoint = check_error(
        r#"
type Node {
  N1
  N2
  N3
}
const left = set.of(N1, N2)
const right = set.of(N2, N3)
state node: Node
init { choose n in left { node = n } }
step { next { node' = node } }
spec main { symmetric left, right }
"#,
    );
    assert!(disjoint.contains("symmetric sets must be disjoint; N2 appears more than once"));

    let limit = check_error(
        r#"
type Node {
  N1
  N2
  N3
  N4
  N5
  N6
  N7
  N8
}
const nodes = Node
state node: Node
init { choose n in nodes { node = n } }
step { next { node' = node } }
spec main { symmetric nodes }
"#,
    );
    assert!(limit.contains("symmetric group has 40,320 permutations, exceeding the limit of 5,040; remove a set from symmetric or use a smaller scenario"));

    let pick = check_error(
        r#"
type Node {
  N1
  N2
}
const nodes = Node
state node: Node
init { node = pick nodes }
step { next { node' = node } }
spec main { symmetric nodes }
"#,
    );
    assert!(pick.contains("symmetric nodes: pick can choose a different value"));

    let helper_pick = check_error(
        r#"
type Node {
  N1
  N2
}
const nodes = Node
fn choose_one(items: Set(a)) -> a { pick items }
state node: Node
init { node = choose_one(nodes) }
step { next { node' = node } }
spec main { symmetric nodes }
"#,
    );
    assert!(helper_pick.contains("symmetric nodes: pick can choose a different value"));
}

#[test]
fn singleton_sets_are_omitted_from_tlc_symmetry() {
    let source = r#"
type Node {
  N1
  N2
}
param nodes: Set(Node)
state node: Node
init { choose n in nodes { node = n } }
step { next { node' = node } }
invariant selected { node in nodes }
spec main {
  symmetric nodes
  run one
}
scenario one { nodes = set.of(N1) }
"#;
    let declarations = parser::parse("singleton.tal", source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Singleton").unwrap();
    assert!(!compilation.artifacts.source.contains("TaliaSymmetry"));
    assert!(
        compilation
            .artifacts
            .jobs
            .iter()
            .all(|job| !job.config.contains("SYMMETRY"))
    );
    assert!(
        compilation
            .artifacts
            .jobs
            .iter()
            .all(|job| job.symmetry.as_ref().unwrap().group_size == 1)
    );
}

#[test]
fn unsymmetric_spec_uses_model_values_but_keeps_the_full_graph() {
    let source = r#"
type Node {
  N1
  N2
}
param nodes: Set(Node)
state node: Node
init { choose n in nodes { node = n } }
step { next { node' = node } }
invariant selected { node in nodes }
spec reduced {
  symmetric nodes
  run pair
}
spec plain { run pair }
scenario pair { nodes = set.of(N1, N2) }
"#;
    let declarations = parser::parse("two-specs.tal", source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "TwoSpecs").unwrap();
    let plain = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.spec == "plain" && job.kind == "invariant")
        .unwrap();
    assert!(plain.config.contains("CONSTANT Node_N1 = Node_N1"));
    assert!(plain.config.contains("v_nodes = {Node_N1, Node_N2}"));
    assert!(!plain.config.contains("SYMMETRY"));

    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let states = |spec| {
        report
            .jobs
            .iter()
            .find(|job| job.spec == spec && job.kind == "invariant")
            .unwrap()
            .states
    };
    assert_eq!(states("reduced"), Some(1));
    assert_eq!(states("plain"), Some(2));
}

#[test]
fn deadlock_detection_runs_on_orbits() {
    let source = r#"
type Node {
  N1
  N2
}
const nodes = Node
state node: Node
init { choose n in nodes { node = n } }
action blocked {
  require False
  next { node' = node }
}
step { blocked }
spec main { symmetric nodes }
"#;
    let declarations = parser::parse("symmetric-deadlock.tal", source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "SymmetricDeadlock").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let structural = report
        .jobs
        .iter()
        .find(|job| job.kind == "structural")
        .unwrap();
    assert_eq!(structural.actual, talia::trace::Actual::Deadlock);
    assert_eq!(structural.states, Some(1));
    assert_eq!(structural.symmetry.as_ref().unwrap().orbits, Some(1));
}

#[test]
fn constructors_outside_the_sets_remain_fixed_sentinels() {
    let source = r#"
type Value {
  V1
  V2
  NoValue
}
const values = set.of(V1, V2)
state chosen: Value
init { chosen = NoValue }
step {
  choose value in values {
    next { chosen' = value }
  }
}
invariant typed { chosen in Value }
spec main { symmetric values }
"#;
    let declarations = parser::parse("symmetric-sentinel.tal", source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "SymmetricSentinel").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let invariant = report
        .jobs
        .iter()
        .find(|job| job.kind == "invariant")
        .unwrap();
    assert_eq!(invariant.states, Some(2));
    assert_eq!(invariant.symmetry.as_ref().unwrap().group_size, 2);
    assert_eq!(invariant.symmetry.as_ref().unwrap().orbits, Some(2));
}

#[test]
fn multiple_orbits_keep_symmetric_classes_and_fixed_sentinels_distinct() {
    let (checked, compilation) = compile_fixture("multi-orbit", "MultiOrbit");
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let invariant = |spec| {
        report
            .jobs
            .iter()
            .find(|job| job.spec == spec && job.property == "typed")
            .unwrap()
    };
    let reduced = invariant("reduced");
    assert_eq!(reduced.actual, talia::trace::Actual::Holds);
    assert_eq!(reduced.states, Some(4));
    assert_eq!(reduced.symmetry.as_ref().unwrap().group_size, 12);
    assert_eq!(reduced.symmetry.as_ref().unwrap().orbits, Some(4));

    let plain = invariant("plain");
    assert_eq!(plain.actual, talia::trace::Actual::Holds);
    assert_eq!(plain.states, Some(12));
    assert_eq!(plain.symmetry, None);
}

mod tool_tlc;
