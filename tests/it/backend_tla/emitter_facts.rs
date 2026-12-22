use std::path::PathBuf;
use talia::{backend, check, modules, parser};

mod tool_tlc;

const FIXTURES: &str = "tests/fixtures/emitter-facts";

const RULES: &[&str] = &[
    "fixed-read-key",
    "fixed-update-key",
    "fixed-state-key",
    "fixed-state-path",
    "distinct-paths",
    "distinct-keys",
    "nonempty-list",
    "list-index",
    "type-membership",
    "membership",
    "implied-domain",
    "pick-guards",
    "pick-filters",
    "range-value",
    "range-force",
    "range-write",
    "range-entries",
    "type-ok-range",
    "type-ok-domain",
    "dominated-check",
    "known-tag",
    "proved-override",
    "proved-domain",
    "slice-bound",
    "strict-args",
    "total-constant",
    "state-subset",
    "chosen-subset",
    "subset",
    "bounds",
    "rows",
    "distinct",
    "pattern-fields",
    "calls",
    "action-parameters",
    "range-parameter",
    "range-field",
    "range-integer",
    "lazy-values",
    "step-invariants",
    "temporal-forms",
];

const STRICT_ONLY: &[(&str, &str)] = &[
    ("lazy-values/const_lazy", "Holds"),
    ("lazy-values/derived_lazy", "Holds"),
    ("lazy-values/filter_subsets", "Holds"),
    ("lazy-values/fn_result_map", "Holds"),
    ("lazy-values/let_lazy", "Holds"),
    ("lazy-values/map_filter_domain", "Holds"),
    ("lazy-values/parameter_domain_map", "Holds"),
    ("lazy-values/r3c_local_short_circuit", "Counterexample"),
    ("range-force/absent_key_argument", "Holds"),
    ("range-force/unread_failing_argument", "Holds"),
    ("state-subset/next_value_read", "Holds"),
    ("strict-args/case_wildcard_scrutinee", "Holds"),
    ("strict-args/derived_name", "Holds"),
    ("strict-args/derived_name_action", "Holds"),
    ("strict-args/unread_record_field", "Holds"),
];

fn strict_only(fixture: &Fixture) -> Option<&'static str> {
    STRICT_ONLY
        .iter()
        .find(|(name, _)| fixture.path.ends_with(&format!("/{name}.tal")))
        .map(|(_, verdict)| *verdict)
}

#[derive(Clone)]
struct Fixture {
    path: String,
    rule: String,
    expect: Option<String>,
    holds: bool,
    at: Vec<String>,
    site: Option<String>,
}

fn fixtures() -> Vec<Fixture> {
    let mut found = vec![];
    for rule in std::fs::read_dir(FIXTURES).unwrap() {
        let rule = rule.unwrap().path();
        for model in std::fs::read_dir(&rule).unwrap() {
            let path: PathBuf = model.unwrap().path();
            if path.is_dir() || path.extension().and_then(|ext| ext.to_str()) != Some("tal") {
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap();
            let mut lines = text.lines();
            let rule = lines
                .next()
                .unwrap()
                .strip_prefix("# rule: ")
                .unwrap()
                .to_string();
            let expect = lines.next().unwrap().strip_prefix("# expect: ").unwrap();
            let mut at = vec![];
            let mut site = None;
            for line in lines.take_while(|line| line.starts_with("# ")) {
                if let Some(places) = line.strip_prefix("# at: ") {
                    at.extend(places.split(", ").map(str::to_string));
                } else if let Some(name) = line.strip_prefix("# site: ") {
                    site = Some(name.to_string());
                }
            }
            found.push(Fixture {
                path: path.to_string_lossy().into_owned(),
                rule,
                expect: (expect != "verdict" && expect != "holds").then(|| expect.to_string()),
                holds: expect == "holds",
                at,
                site,
            });
        }
    }
    found.sort_by(|a, b| a.path.cmp(&b.path));
    found
}

fn checked(fixture: &Fixture) -> check::Checked {
    let entry = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(&fixture.path);
    let provider = modules::DiskProvider::new(&entry).unwrap();
    let project = modules::load(&provider, provider.entry())
        .unwrap_or_else(|error| panic!("{}: {error}", fixture.path));
    check::check_with_names(project.declarations, project.names)
        .unwrap_or_else(|error| panic!("{}: {error}", fixture.path))
}

fn compile(checked: &check::Checked, tla_passes: backend::TlaPasses) -> backend::Compilation {
    compile_fixture(checked, tla_passes, false)
}

fn compile_fixture(
    checked: &check::Checked,
    tla_passes: backend::TlaPasses,
    strict_tla: bool,
) -> backend::Compilation {
    let options = backend::CompileOptions {
        tla_passes,
        strict_tla,
        ..Default::default()
    };
    backend::compile_with_options(checked, "Model", options).unwrap()
}

fn definition(text: &str, name: &str) -> Option<String> {
    let start = text.lines().position(|line| {
        line.strip_prefix(name)
            .is_some_and(|rest| rest.starts_with(" ==") || rest.starts_with('('))
    })?;
    Some(
        text.lines()
            .skip(start)
            .take_while(|line| !line.is_empty())
            .collect::<Vec<_>>()
            .join("\n"),
    )
}

fn located(text: &str, message: &str) -> Vec<String> {
    let mut found = text
        .split('"')
        .filter(|part| part.starts_with("Talia "))
        .filter_map(|part| {
            let place = &part[..part.find(&format!(": {message}"))?];
            let mut parts = place.rsplitn(3, ':');
            let column = parts.next()?;
            let line = parts.next()?;
            Some(format!("{line}:{column}"))
        })
        .collect::<Vec<_>>();
    found.sort();
    found.dedup();
    found
}

fn forces(text: &str) -> usize {
    let mut count = text.matches("} #").count();
    for (start, _) in text.match_indices("IF (") {
        let rest = &text[start + 3..];
        let mut depth = 0;
        let mut end = None;
        for (index, character) in rest.char_indices() {
            match character {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(index);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(end) = end else { continue };
        let condition = &rest[1..end];
        let condition = condition
            .strip_prefix('(')
            .and_then(|inner| inner.strip_suffix(')'))
            .unwrap_or(condition);
        if let Some((left, right)) = condition.split_once(" = ")
            && left == right
        {
            count += 1;
        }
    }
    count
}

#[test]
fn each_rule_has_two_must_fail_models() {
    let fixtures = fixtures();
    for rule in RULES {
        let count = fixtures.iter().filter(|f| f.rule == *rule).count();
        assert!(count >= 2, "{rule} has {count} must-fail models");
    }
    for fixture in &fixtures {
        assert!(
            RULES.contains(&fixture.rule.as_str()),
            "{}: {}",
            fixture.path,
            fixture.rule
        );
        assert!(fixture.path.contains(&format!("/{}/", fixture.rule)));
    }
}

#[test]
fn strict_only_names_existing_models() {
    let fixtures = fixtures();
    for (name, verdict) in STRICT_ONLY {
        assert!(
            fixtures
                .iter()
                .any(|f| f.path.ends_with(&format!("/{name}.tal"))),
            "{name}"
        );
        assert!(["Holds", "Counterexample"].contains(verdict), "{name}");
    }
}

#[test]
fn must_fail_models_keep_each_check_of_the_reference_text() {
    let mut failures = vec![];
    for (fixture, strict_tla) in fixtures()
        .into_iter()
        .flat_map(|fixture| [true, false].map(|flag| (fixture.clone(), flag)))
    {
        let checked = checked(&fixture);
        let default = compile_fixture(&checked, backend::TlaPasses::default(), strict_tla);
        let reference = compile_fixture(&checked, backend::TlaPasses::no_proofs(), strict_tla);
        let fixture = Fixture {
            path: format!("{} (strict-tla {strict_tla})", fixture.path),
            ..fixture
        };
        if !reference.target.ledger.entries.is_empty() {
            failures.push(format!(
                "{}: the no-proofs text has ledger entries",
                fixture.path
            ));
        }
        if let Some(site) = fixture.site.as_ref().filter(|_| strict_tla) {
            let kept = definition(&default.artifacts.source, site).unwrap_or_default();
            let wanted = definition(&reference.artifacts.source, site).unwrap_or_default();
            if forces(&wanted) == 0 {
                failures.push(format!("{}: no force in {site}", fixture.path));
            } else if forces(&kept) < forces(&wanted) {
                failures.push(format!(
                    "{}: {site} lost a force\ndefault:\n{kept}\nno-proofs:\n{wanted}",
                    fixture.path
                ));
            }
        }
        let Some(expect) = &fixture.expect else {
            continue;
        };
        let kept = located(&default.artifacts.source, expect);
        let mut wanted = located(&reference.artifacts.source, expect);
        if !fixture.at.is_empty() {
            wanted.retain(|place| fixture.at.contains(place));
        }
        if wanted.is_empty() {
            failures.push(format!("{}: no check in the reference text", fixture.path));
        } else if !wanted.iter().all(|place| kept.contains(place)) {
            failures.push(format!(
                "{}: checks {kept:?}, reference {wanted:?}",
                fixture.path
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} failing models:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

const POSITIVE: &str = "
const nodes = 0..2
state m[nodes]: 0..3
state xs: List(Int)
init {
  m = {i in nodes |-> 0}
  xs = [1]
}
action bump(k: Int) {
  require m[k] < 3
  next { m'[k] = m[k] + 1 }
}
step { choose k in nodes { bump(k) } }
invariant first { !list.is_empty(xs) && list.first(xs) > 0 }
spec main {}
";

#[test]
fn facts_mode_puts_each_check_back_and_states_the_facts() {
    let checked = check::check(parser::parse("facts.tal", POSITIVE).unwrap()).unwrap();
    let default = compile(&checked, backend::TlaPasses::default());
    let facts = compile(&checked, backend::TlaPasses::facts());
    let reference = compile(&checked, backend::TlaPasses::no_proofs());
    let rules = |compilation: &backend::Compilation| {
        let mut rules = compilation
            .target
            .ledger
            .entries
            .iter()
            .map(|fact| (fact.rule, fact.class, fact.origin.line))
            .collect::<Vec<_>>();
        rules.sort_by_key(|entry| format!("{entry:?}"));
        rules
    };
    let ledger = rules(&default);
    for rule in ["fixed-read-key", "fixed-state-key", "type-ok-range"] {
        assert!(ledger.iter().any(|entry| entry.0 == rule), "{ledger:?}");
    }
    assert_eq!(rules(&facts), ledger);
    assert!(reference.target.ledger.entries.is_empty());
    let text = &default.artifacts.source;
    assert!(!text.contains("talia internal"), "{text}");
    assert!(!text.contains("TaliaEmitterFacts"), "{text}");
    let text = &facts.artifacts.source;
    assert!(
        text.contains("talia internal: emitter fact failed: fixed-read-key at facts.tal:10:"),
        "{text}"
    );
    assert!(text.contains("TaliaEmitterFacts =="), "{text}");
    assert!(text.contains("fixed-domain at facts.tal:3:"), "{text}");
    assert!(text.contains("state-range at facts.tal:3:"), "{text}");
    let text = &reference.artifacts.source;
    assert!(text.contains("map lookup key is absent"), "{text}");
    assert!(
        text.contains("indexed update is outside the fixed domain"),
        "{text}"
    );
    let type_ok = text.split("TaliaTypeOK ==").nth(1).unwrap_or_default();
    let type_ok = type_ok.split("\n\n").next().unwrap_or_default();
    assert!(type_ok.contains("DOMAIN v_m"), "{text}");
}

#[test]
fn apalache_facts_are_plain_and_stay_out_of_type_ok() {
    let source = POSITIVE
        .replace("state xs: List(Int)\n", "")
        .replace("  xs = [1]\n", "")
        .replace(
            "invariant first { !list.is_empty(xs) && list.first(xs) > 0 }\n",
            "",
        );
    let checked = check::check(parser::parse("facts.tal", &source).unwrap()).unwrap();
    let options = backend::CompileOptions {
        tla_passes: backend::TlaPasses::facts(),
        ..Default::default()
    };
    let text = backend::compile_apalache_with_options(&checked, "Model", None, options)
        .unwrap()
        .artifacts
        .source;
    let facts = text
        .split("TaliaEmitterFacts ==")
        .nth(1)
        .unwrap_or_default();
    assert!(!facts.is_empty(), "{text}");
    let definition = facts.split("\n\n").next().unwrap_or_default();
    assert!(!definition.contains("talia internal"), "{text}");
    for rule in ["fixed-read-key", "fixed-state-key"] {
        let restored = format!("talia internal: emitter fact failed: {rule} at facts.tal:");
        assert!(text.contains(&restored), "{rule}: {text}");
    }
    let type_ok = text.split("TaliaTypeOK ==").nth(1).unwrap_or_default();
    let type_ok = type_ok.split("\n\n").next().unwrap_or_default();
    assert!(!type_ok.contains("TaliaEmitterFacts"), "{text}");
}

#[test]
fn facts_assumptions_read_no_bound_name_of_a_property() {
    let path = "tests/fixtures/contracts/parameterized_options.tal";
    let source = std::fs::read_to_string(path).unwrap();
    let checked = check::check(parser::parse(path, &source).unwrap()).unwrap();
    let text = compile(&checked, backend::TlaPasses::facts())
        .artifacts
        .source;
    let assumptions = text
        .split("TaliaEmitterAssumptions ==")
        .nth(1)
        .unwrap_or_default();
    let assumptions = assumptions.split("\n\n").next().unwrap_or_default();
    assert!(!assumptions.is_empty(), "{text}");
    for word in assumptions.split(|c: char| !c.is_alphanumeric() && c != '_') {
        if word.starts_with("local_generated_") {
            assert!(
                assumptions.contains(&format!("{word} ==")),
                "{word} is not bound in the assumption\n{assumptions}"
            );
        }
    }
}
