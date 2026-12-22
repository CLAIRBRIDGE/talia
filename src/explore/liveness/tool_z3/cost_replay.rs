use super::*;
use crate::{backend, check, parser, symbolic};

fn changes_key(changes: &[Change]) -> Vec<(String, Option<trace::Value>, trace::Value)> {
    let mut values = changes
        .iter()
        .map(|c| (c.path.clone(), c.before.clone(), c.after.clone()))
        .collect::<Vec<_>>();
    values.sort();
    values
}

fn replay<'a>(explorer: &Explorer<'a>, job: &Job, trace: &Trace) -> Vec<State<'a>> {
    let first = trace.steps.first().expect("nonempty counterexample");
    let initial = explorer
        .initial_states(&job.scenario)
        .unwrap()
        .into_iter()
        .find(|s| changes_key(&state_changes(explorer, None, s)) == changes_key(&first.changes))
        .expect("symbolic trace must start in a native initial state");
    let mut states = vec![initial];
    for step in trace.steps.iter().skip(1) {
        let before = states.last().unwrap();
        let next = explorer
            .successors(&job.scenario, before)
            .unwrap()
            .into_iter()
            .map(|t| t.successor)
            .chain(std::iter::once(before.clone()))
            .find(|s| {
                changes_key(&state_changes(explorer, Some(before), s)) == changes_key(&step.changes)
            })
            .expect("symbolic step must be a native transition or specification stutter");
        states.push(next);
    }
    states
}

fn temporal_failure<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    expression: ExprId,
    mut states: Vec<State<'a>>,
    end: &TraceEnd,
) {
    let start = match end {
        TraceEnd::Loop { step } => {
            assert_eq!(
                states.last(),
                states.get(*step),
                "lasso closes at the claimed state"
            );
            states.pop();
            *step
        }
        TraceEnd::Stuttering { step } => {
            assert_eq!(*step, states.len() - 1);
            *step
        }
    };
    assert!(start < states.len());
    let n = states.len();
    let next = |i| if i + 1 < n { i + 1 } else { start };
    let mut store = FormulaStore::new(explorer, &job.scenario);
    let root = store.build(ExpressionRef::plain(expression), true).unwrap();
    let mut values: Vec<Vec<bool>> = Vec::new();
    for formula in &store.formulas {
        let mut result = match formula {
            Formula::True => vec![true; n],
            Formula::False => vec![false; n],
            Formula::Literal(e, positive) => states
                .iter()
                .map(|s| {
                    let Value::Bool(v) = store.eval(e, Some(s)).unwrap() else {
                        panic!("Boolean atom")
                    };
                    v == *positive
                })
                .collect(),
            Formula::Step(e, inner, positive) => (0..n)
                .map(|i| {
                    let after = &states[next(i)];
                    let holds = states[i] != *after
                        && store.eval_step(e, &states[i], after).unwrap() == *inner;
                    holds == *positive
                })
                .collect(),
            Formula::And(a, b) => (0..n)
                .map(|i| values[*a as usize][i] && values[*b as usize][i])
                .collect(),
            Formula::Or(a, b) => (0..n)
                .map(|i| values[*a as usize][i] || values[*b as usize][i])
                .collect(),
            Formula::Next(a) => (0..n).map(|i| values[*a as usize][next(i)]).collect(),
            Formula::Until(..) => vec![false; n],
            Formula::Release(..) => vec![true; n],
        };
        if let Formula::Until(a, b) | Formula::Release(a, b) = formula {
            loop {
                let updated: Vec<_> = (0..n)
                    .map(|i| {
                        let a = values[*a as usize][i];
                        let b = values[*b as usize][i];
                        if matches!(formula, Formula::Until(..)) {
                            b || (a && result[next(i)])
                        } else {
                            b && (a || result[next(i)])
                        }
                    })
                    .collect();
                if updated == result {
                    break;
                }
                result = updated;
            }
        }
        values.push(result);
    }
    assert!(
        values[root as usize][0],
        "native evaluation must falsify the temporal property on this exact lasso"
    );
}

fn model_rejection(path: &str, scenario: &str, property: &str, error: &str) -> bool {
    let Some((_, detail)) = error
        .strip_prefix(&format!("Talia {path}:"))
        .and_then(|s| s.split_once(": "))
    else {
        return false;
    };
    let unsupported = detail.strip_prefix("not supported on --engine symbolic yet: ");
    let nonfinite = unsupported == Some("a set whose element type is not finite");
    let outside = detail.strip_suffix(" is outside its declared range");
    let unreachable = detail.strip_prefix("reached unreachable: ");
    match (path, scenario, property) {
        (
            "tests/fixtures/symbolic/closed-parameter-ranges.tal",
            _,
            "<structural>" | "still_zero",
        ) => matches!(
            (scenario, outside),
            ("bad_int" | "two_faults", Some("number"))
                | ("bad_set", Some("numbers"))
                | ("bad_sets", Some("groups"))
                | ("bad_map_key" | "bad_map_value", Some("mapping"))
                | ("bad_record", Some("slot"))
                | ("bad_list", Some("sequence"))
        ),
        ("tests/fixtures/symbolic/int_range_edges.tal", _, "<structural>" | "ok") => matches!(
            (scenario, outside),
            ("neg_low", Some("neg"))
                | ("one_out", Some("one"))
                | ("empty_in", Some("empty"))
                | ("inner_out", Some("nest"))
        ),
        ("tests/fixtures/symbolic/fixed-domain-second-error.tal", "main", "<structural>") => {
            detail == "second does not have its declared fixed key set"
        }
        ("tests/fixtures/symbolic/fixed-domain-symbolic-miss.tal", "main", "<structural>")
        | (
            "tests/fixtures/symbolic/key-slots-absent-row.tal",
            "main",
            "<structural>" | "required_row",
        ) => detail == "map lookup key is absent",
        ("tests/fixtures/symbolic/known-set-domains.tal", "pair", _) => matches!(
            (property, unreachable),
            ("<structural>" | "folded_error", Some("folded member"))
                | ("to_set_error", Some("list member"))
                | ("rotations_error", Some("rotation member"))
                | ("permutations_error", Some("permutation member"))
                | ("keys_error", Some("map key"))
                | ("bounded_error", Some("bounded member"))
        ),
        (
            "tests/fixtures/symbolic/member-error-activity.tal",
            "present",
            "<structural>" | "guarded_members",
        ) => unreachable == Some("member two"),
        (
            "tests/fixtures/symbolic/quantifier-budget.tal",
            "main",
            "<structural>" | "member_error",
        ) => unreachable == Some("budget member"),
        (
            "tests/fixtures/symbolic/choice-guard-list.tal",
            "main",
            "none_enabled" | "some_enabled",
        )
        | (
            "tests/fixtures/symbolic/old-form-constant-sets.tal",
            "main",
            "sorted_list" | "smallest" | "largest_wrong",
        )
        | ("tests/fixtures/symbolic/temporal-domain-member.tal", "main", "each_member") => {
            nonfinite
        }
        (
            "tests/fixtures/symbolic/guarded-domain-under-binder.tal",
            "main",
            "image_under_binder",
        ) => unsupported == Some("set image over a non-enumerable domain"),
        ("tests/fixtures/symbolic/permutations-of-parameters.tal", "full", "ordered") => {
            unsupported == Some("list.permutations exceeds the computed symbolic capacity of 3")
        }
        ("tests/fixtures/symbolic/universe-size.tal", "main", "<structural>" | "small") => {
            unsupported
                == Some(
                    "set.size requires a small finite element domain or an enumerable set expression",
                )
        }
        ("tests/fixtures/contracts/local_empty_types.tal", "main", "empty_maps") => unsupported
            .and_then(|s| {
                s.strip_prefix("map comprehension has unresolved symbolic type Map(Variable(")
            })
            .and_then(|s| s.strip_suffix("), Bool)"))
            .is_some_and(|s| s.parse::<u32>().is_ok()),
        _ => false,
    }
}

fn expected_gap(result: &trace::JobReport, jobs: &[trace::JobReport]) -> bool {
    let Some(names) = result
        .reason
        .as_deref()
        .and_then(|s| s.strip_prefix(trace::STRUCTURAL_COVERAGE_INCOMPLETE))
    else {
        return false;
    };
    result.kind == "structural"
        && names.split(", ").all(|name| {
            jobs.iter().any(|job| {
                job.scenario == result.scenario
                    && job.spec == result.spec
                    && job.property == name
                    && job.actual == Actual::ToolError
            })
        })
}

fn checked_result(paths: &[String], result: &trace::JobReport, jobs: &[trace::JobReport]) {
    match result.actual {
        Actual::ToolError
            if paths.len() == 1
                && model_rejection(
                    &paths[0],
                    &result.scenario,
                    &result.property,
                    result.error.as_deref().unwrap_or_default(),
                ) => {}
        Actual::NotChecked if expected_gap(result, jobs) => {}
        Actual::Counterexample
        | Actual::Holds
        | Actual::BoundedHolds
        | Actual::Witness
        | Actual::BoundedUnreachable => {}
        _ => panic!(
            "{paths:?} {} {} returned {:?}: {:?} {:?}",
            result.scenario, result.property, result.actual, result.error, result.reason
        ),
    }
}

#[test]
fn cost_symbolic_counterexamples_replay_on_native() {
    let mut cases: Vec<Vec<String>> = std::fs::read_dir("tests/fixtures/symbolic")
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.is_file() && path.extension().and_then(|ext| ext.to_str()) == Some("tal")
        })
        .map(|path| vec![path.to_string_lossy().into_owned()])
        .collect();
    cases.sort();
    for paths in [
        vec![
            "examples/public/drafts/simple.tal",
            "examples/public/drafts/simple-execution.tal",
        ],
        vec![
            "examples/public/drafts/simple.tal",
            "examples/public/drafts/simple-fair.tal",
        ],
        vec![
            "examples/public/drafts/handshake.tal",
            "examples/public/drafts/handshake-execution.tal",
        ],
        vec!["tests/fixtures/contracts/allow_stuttering.tal"],
        vec!["tests/fixtures/contracts/env_fairness.tal"],
        vec!["tests/fixtures/contracts/fair_instance_choice.tal"],
        vec!["tests/fixtures/contracts/fairness_report.tal"],
        vec!["tests/fixtures/contracts/fairness_scope.tal"],
        vec!["tests/fixtures/contracts/implied_main.tal"],
        vec!["tests/fixtures/contracts/local_empty_types.tal"],
        vec!["tests/fixtures/contracts/spec_clauses.tal"],
        vec!["tests/fixtures/contracts/spec_expectations.tal"],
        vec!["tests/fixtures/contracts/strong_fairness.tal"],
        vec!["tests/fixtures/contracts/temporal_equality.tal"],
        vec!["tests/fixtures/constraints/state.tal"],
        vec!["tests/fixtures/liveness/constraint.tal"],
        vec!["tests/fixtures/liveness/ring.tal"],
        vec!["tests/fixtures/liveness/strong_frame.tal"],
    ] {
        cases.push(paths.into_iter().map(String::from).collect());
    }

    let started = std::time::Instant::now();
    let inputs = cases.len();
    let mut replayed = 0;
    let mut rejected = 0;
    for paths in cases {
        let mut declarations = Vec::new();
        for path in &paths {
            declarations
                .extend(parser::parse(path, &std::fs::read_to_string(path).unwrap()).unwrap());
        }
        let checked = check::check(declarations).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = symbolic::check(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            6,
            Duration::from_secs(30),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        assert_eq!(
            report.jobs.len(),
            compilation.artifacts.jobs.len(),
            "{paths:?}"
        );
        let arena = crate::explore::ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        for (job, result) in compilation.artifacts.jobs.iter().zip(&report.jobs) {
            checked_result(&paths, result, &report.jobs);
            if result.actual != Actual::Counterexample {
                rejected += usize::from(result.actual == Actual::ToolError);
                continue;
            }
            let trace = result.trace.as_ref().expect("counterexample has trace");
            let states = replay(&explorer, job, trace);
            let property = explorer
                .model
                .symbols
                .iter()
                .position(|s| s.source_name == job.checked_property())
                .unwrap();
            let Some(DefinitionKind::Value(expression)) = explorer.definitions[property] else {
                panic!("property expression")
            };
            if job.kind == "temporal" {
                temporal_failure(
                    &explorer,
                    job,
                    *expression,
                    states,
                    trace.end.as_ref().unwrap(),
                );
            } else {
                let mut environment = explorer.scenario_environment(&job.scenario).unwrap();
                let last = states.last().unwrap();
                let holds = if job.step {
                    explorer
                        .eval_step_bool(
                            *expression,
                            &states[states.len() - 2],
                            last,
                            &mut environment,
                        )
                        .unwrap()
                } else {
                    explorer
                        .eval_bool(*expression, Some(last), &mut environment)
                        .unwrap()
                };
                assert!(!holds, "native property must fail at the reported end");
            }
            replayed += 1;
        }
    }
    assert!(replayed > 0);
    eprintln!(
        "Z3 replay: {inputs} inputs, {replayed} counterexamples, {rejected} expected errors, {} ms",
        started.elapsed().as_millis()
    );
}
