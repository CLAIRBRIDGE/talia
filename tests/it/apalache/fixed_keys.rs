use crate::support;
use serde_json::Value;
use std::process::Command;

const FIXTURES: &str = "tests/fixtures/emitter-facts";
const MODELS: &str = "tests/fixtures/apalache-fixed-keys";

const EXPECTED: &[(&str, &[(&str, &str, &str)])] = &[
    (
        "fixed-read-key/after_read_outside",
        &[
            ("<structural>", "BoundedHolds", ""),
            ("ok", "ToolError", "7:3: map lookup key is absent"),
        ],
    ),
    (
        "fixed-read-key/binder_past_domain",
        &[
            (
                "<structural>",
                "ToolError",
                "8:32: map lookup key is absent",
            ),
            ("ok", "ToolError", "8:32: map lookup key is absent"),
        ],
    ),
    (
        "fixed-read-key/one_call_outside",
        &[(
            "<structural>",
            "ToolError",
            "8:11: map lookup key is absent",
        )],
    ),
    (
        "fixed-update-key/binder_outside",
        &[
            (
                "<structural>",
                "ToolError",
                "8:23: map update key is outside the fixed domain",
            ),
            (
                "grows",
                "ToolError",
                "8:23: map update key is outside the fixed domain",
            ),
        ],
    ),
    (
        "fixed-update-key/literal_outside",
        &[
            (
                "<structural>",
                "ToolError",
                "8:34: map update key is outside the fixed domain",
            ),
            (
                "grows",
                "ToolError",
                "8:34: map update key is outside the fixed domain",
            ),
        ],
    ),
    (
        "fixed-state-key/binder_outside",
        &[(
            "<structural>",
            "ToolError",
            "7:34: indexed update is outside the fixed domain",
        )],
    ),
    (
        "fixed-state-key/subset_gains_outside",
        &[(
            "<structural>",
            "ToolError",
            "14:10: indexed update is outside the fixed domain",
        )],
    ),
    (
        "fixed-state-path/inner_outside_row",
        &[
            ("<structural>", "BoundedHolds", ""),
            ("rows", "Counterexample", ""),
        ],
    ),
    (
        "fixed-state-path/outer_outside",
        &[(
            "<structural>",
            "ToolError",
            "8:10: indexed update is outside the fixed domain",
        )],
    ),
    (
        "state-subset/added_element",
        &[
            (
                "<structural>",
                "ToolError",
                "19:30: map lookup key is absent",
            ),
            ("ok", "ToolError", "19:30: map lookup key is absent"),
        ],
    ),
    (
        "state-subset/literal_outside",
        &[
            (
                "<structural>",
                "ToolError",
                "14:30: map lookup key is absent",
            ),
            ("ok", "ToolError", "14:30: map lookup key is absent"),
        ],
    ),
    (
        "state-subset/member_and_outside",
        &[
            (
                "<structural>",
                "ToolError",
                "14:30: map lookup key is absent",
            ),
            ("ok", "ToolError", "14:30: map lookup key is absent"),
        ],
    ),
    (
        "state-subset/next_value_read",
        &[
            ("<structural>", "BoundedHolds", ""),
            ("ok", "ToolError", "23:23: v is outside its declared range"),
        ],
    ),
    (
        "state-subset/union_other_state",
        &[
            (
                "<structural>",
                "ToolError",
                "16:30: map lookup key is absent",
            ),
            ("ok", "ToolError", "16:30: map lookup key is absent"),
        ],
    ),
    (
        "state-subset/write_in_other_module",
        &[
            (
                "<structural>",
                "ToolError",
                "19:30: map lookup key is absent",
            ),
            ("ok", "ToolError", "19:30: map lookup key is absent"),
        ],
    ),
    (
        "rows/entry_adds_key",
        &[
            ("<structural>", "BoundedHolds", ""),
            ("ok", "BoundedHolds", ""),
        ],
    ),
    (
        "rows/entry_write_smaller_row",
        &[
            (
                "<structural>",
                "ToolError",
                "11:16: map lookup key is absent",
            ),
            ("ok", "ToolError", "11:16: map lookup key is absent"),
        ],
    ),
    (
        "rows/other_fixed_state",
        &[
            (
                "<structural>",
                "ToolError",
                "16:16: map lookup key is absent",
            ),
            ("ok", "ToolError", "16:16: map lookup key is absent"),
        ],
    ),
    (
        "rows/shrinking_row",
        &[
            (
                "<structural>",
                "ToolError",
                "11:33: map lookup key is absent",
            ),
            ("ok", "ToolError", "11:33: map lookup key is absent"),
        ],
    ),
    (
        "rows/update_adds_key",
        &[
            ("<structural>", "BoundedHolds", ""),
            ("ok", "BoundedHolds", ""),
        ],
    ),
    (
        "subset/difference_keeps_left",
        &[
            (
                "<structural>",
                "ToolError",
                "7:42: map lookup key is absent",
            ),
            ("ok", "ToolError", "7:42: map lookup key is absent"),
        ],
    ),
    (
        "subset/function_body",
        &[
            (
                "<structural>",
                "ToolError",
                "10:35: map lookup key is absent",
            ),
            ("ok", "ToolError", "10:35: map lookup key is absent"),
        ],
    ),
    (
        "subset/union_domain",
        &[
            (
                "<structural>",
                "ToolError",
                "7:43: map lookup key is absent",
            ),
            ("ok", "ToolError", "7:43: map lookup key is absent"),
        ],
    ),
    ("chosen-subset/filter_of_other_family", &[]),
    ("chosen-subset/fragment_two_domains", &[]),
    ("chosen-subset/larger_constant_family", &[]),
    ("chosen-subset/state_base", &[]),
    (
        "calls/escaping_function",
        &[
            (
                "<structural>",
                "ToolError",
                "13:41: k is outside its declared range",
            ),
            ("ok", "ToolError", "13:41: k is outside its declared range"),
        ],
    ),
    (
        "calls/escaping_lookup",
        &[
            ("<structural>", "ToolError", "7:3: map lookup key is absent"),
            ("ok", "ToolError", "7:3: map lookup key is absent"),
        ],
    ),
    (
        "calls/function_two_calls",
        &[
            (
                "<structural>",
                "ToolError",
                "7:9: k is outside its declared range",
            ),
            ("ok", "ToolError", "7:9: k is outside its declared range"),
        ],
    ),
    (
        "calls/key_two_calls",
        &[
            ("<structural>", "ToolError", "6:3: map lookup key is absent"),
            ("ok", "ToolError", "6:3: map lookup key is absent"),
        ],
    ),
    (
        "action-parameters/action_calls_action",
        &[(
            "<structural>",
            "ToolError",
            "11:11: map lookup key is absent",
        )],
    ),
    (
        "action-parameters/branch_call_outside",
        &[(
            "<structural>",
            "ToolError",
            "11:11: map lookup key is absent",
        )],
    ),
    (
        "bounds/difference_of_parameter",
        &[(
            "<structural>",
            "ToolError",
            "10:12: k is outside its declared range",
        )],
    ),
    (
        "bounds/negated_parameter",
        &[(
            "<structural>",
            "ToolError",
            "10:12: k is outside its declared range",
        )],
    ),
    (
        "bounds/reversed_assumption",
        &[(
            "<structural>",
            "ToolError",
            "10:12: k is outside its declared range",
        )],
    ),
    (
        "bounds/reversed_assumption_sum",
        &[(
            "<structural>",
            "ToolError",
            "10:12: k is outside its declared range",
        )],
    ),
    (
        "bounds/strict_lower",
        &[(
            "<structural>",
            "ToolError",
            "10:12: k is outside its declared range",
        )],
    ),
    (
        "bounds/strict_lower_sum",
        &[(
            "<structural>",
            "ToolError",
            "10:12: k is outside its declared range",
        )],
    ),
];

fn apalache_available(test: &str) -> bool {
    !support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test)
}

fn talia(arguments: &[&str]) -> (Option<Value>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (serde_json::from_slice(&output.stdout).ok(), text)
}

fn apalache(path: &str, extra: &[&str]) -> (Option<Value>, String) {
    let mut arguments = vec![path, "--engine", "apalache", "--length", "4"];
    arguments.extend(["--memory-limit", "3072"]);
    arguments.extend(extra);
    talia(&arguments)
}

fn located(error: &str) -> String {
    error
        .rfind(".tal:")
        .map_or(error, |at| &error[at + 5..])
        .to_string()
}

fn jobs(report: &Option<Value>) -> Vec<(String, String, String)> {
    let Some(report) = report else {
        return vec![];
    };
    let mut found = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
                located(job["error"].as_str().unwrap_or_default()),
            )
        })
        .collect::<Vec<_>>();
    found.sort();
    found
}

fn apalache_text(model: &str, inductive: bool) -> talia::backend::Compilation {
    let path = format!("{MODELS}/{model}.tal");
    let source = std::fs::read_to_string(&path).unwrap();
    let checked = talia::check::check(talia::parser::parse(&path, &source).unwrap()).unwrap();
    if inductive {
        talia::backend::compile_apalache_inductive(&checked, "Model").unwrap()
    } else {
        talia::backend::compile_apalache(&checked, "Model", Some(2)).unwrap()
    }
}

fn checks_at(build: &talia::backend::Compilation, line: usize) -> Vec<String> {
    let mut found = build
        .artifacts
        .runtime_checks
        .iter()
        .filter(|check| check.source.line == line)
        .map(|check| check.message.split(": ").last().unwrap().to_string())
        .collect::<Vec<_>>();
    found.sort();
    found
}

#[test]
fn apalache_text_reads_and_writes_a_proved_key_directly() {
    for (model, action, literal_read) in [
        ("int_keys", 4, None),
        ("enum_keys", 8, Some(11)),
        ("tuple_keys", 4, Some(7)),
        ("string_keys", 4, Some(7)),
        ("nested_keys", 5, None),
    ] {
        let build = apalache_text(model, false);
        let text = &build.artifacts.source;
        assert!(checks_at(&build, action).is_empty(), "{model}: {text}");
        assert!(text.contains(" EXCEPT !["), "{model}: {text}");
        assert!(!text.contains("\\cup"), "{model}: {text}");
        if let Some(line) = literal_read {
            assert_eq!(
                checks_at(&build, line),
                ["map lookup key is absent"],
                "{model}"
            );
        }
        if model != "nested_keys" {
            let inductive = apalache_text(model, true);
            assert!(
                !checks_at(&inductive, action).is_empty(),
                "{model} inductive"
            );
        }
    }
    let unproved = apalache_text("unproved_keys", false);
    assert_eq!(
        checks_at(&unproved, 4),
        [
            "indexed update is outside the fixed domain",
            "map lookup key is absent"
        ]
    );
}

const MUST_FAIL: &[(&str, &str, usize)] = &[
    ("row_alias", "16:16", 1),
    ("row_helper", "16:16", 1),
    ("row_instance", "14:24", 2),
    ("row_key_removed", "16:16", 2),
    ("row_smaller_entry", "16:16", 1),
    ("row_update_outside", "16:16", 2),
    ("row_whole_value", "16:16", 1),
    ("subset_alias", "14:30", 1),
    ("subset_filter", "14:30", 1),
    ("subset_helper", "14:30", 1),
    ("subset_insert", "14:30", 1),
    ("subset_instance", "13:41", 2),
    ("subset_literal", "14:30", 1),
    ("subset_other_state", "15:30", 1),
];

fn disk_apalache_text(path: &str) -> String {
    let entry = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
    let provider = talia::modules::DiskProvider::new(&entry).unwrap();
    let project = talia::modules::load(&provider, provider.entry()).unwrap();
    let checked = talia::check::check_with_names(project.declarations, project.names).unwrap();
    talia::backend::compile_apalache(&checked, "Model", Some(2))
        .unwrap()
        .artifacts
        .source
}

mod tool_apalache {
    use super::*;

    #[test]
    fn inductive_check_from_a_start_outside_the_state_subset_keeps_its_error() {
        if !apalache_available(
            "inductive_check_from_a_start_outside_the_state_subset_keeps_its_error",
        ) || support::skip_without(
            "Z3",
            talia::symbolic::solver::discover().is_ok(),
            "inductive_check_from_a_start_outside_the_state_subset_keeps_its_error",
        ) {
            return;
        }
        let path = format!("{MODELS}/inductive_subset.tal");
        let arguments = [
            path.as_str(),
            "--engine",
            "parity-symbolic",
            "--memory-limit",
            "4096",
            "--inductive",
            "ok",
        ];
        let (report, text) = talia(&arguments);
        let report = report.unwrap_or_else(|| panic!("{text}"));
        for engine in ["symbolic", "apalache"] {
            let job = report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|job| job["property"] == "ok" && job["engine"] == engine)
                .unwrap_or_else(|| panic!("{engine}: {report:#}"));
            assert_eq!(job["actual"], "ToolError", "{engine}: {report:#}");
            assert_eq!(
                located(job["error"].as_str().unwrap_or_default()),
                "9:30: indexed update is outside the fixed domain",
                "{engine}: {report:#}"
            );
        }
    }

    #[test]
    fn must_fail_models_keep_their_apalache_result_in_each_facts_mode() {
        if !apalache_available("must_fail_models_keep_their_apalache_result_in_each_facts_mode") {
            return;
        }
        let runs = std::thread::scope(|scope| {
            let workers = EXPECTED
                .chunks(EXPECTED.len().div_ceil(4))
                .map(|chunk| {
                    scope.spawn(move || {
                        chunk
                            .iter()
                            .map(|(name, expected)| {
                                let path = format!("{FIXTURES}/{name}.tal");
                                let modes = [
                                    &[][..],
                                    &["--emitter-facts", "facts"],
                                    &["--emitter-facts", "no-proofs"],
                                ];
                                let found = modes.map(|mode| apalache(&path, mode));
                                (*name, *expected, found)
                            })
                            .collect::<Vec<_>>()
                    })
                })
                .collect::<Vec<_>>();
            workers
                .into_iter()
                .flat_map(|worker| worker.join().unwrap())
                .collect::<Vec<_>>()
        });
        let mut failures = vec![];
        for (name, expected, [default, facts, no_proofs]) in runs {
            let expected = expected
                .iter()
                .map(|(p, a, e)| (p.to_string(), a.to_string(), e.to_string()))
                .collect::<Vec<_>>();
            if expected.is_empty() {
                if default.0.is_some() || !default.1.contains("pick is not supported") {
                    failures.push(format!("{name}: not refused for pick: {}", default.1));
                }
                continue;
            }
            for (mode, run) in [
                ("default", &default),
                ("facts", &facts),
                ("no-proofs", &no_proofs),
            ] {
                if jobs(&run.0) != expected {
                    failures.push(format!(
                        "{name} {mode}: {:?}, expected {expected:?}",
                        jobs(&run.0)
                    ));
                }
                if run.1.contains("emitter fact failed") {
                    failures.push(format!("{name} {mode}: {}", run.1));
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }

    #[test]
    fn a_fact_that_breaks_keeps_its_lookup_error_where_the_proof_is_active() {
        let test = "a_fact_that_breaks_keeps_its_lookup_error_where_the_proof_is_active";
        if !apalache_available(test) {
            return;
        }
        for (model, place, checks) in MUST_FAIL {
            let path = format!("{MODELS}/must-fail/{model}.tal");
            let text = disk_apalache_text(&path);
            assert_eq!(
                text.matches("map lookup key is absent").count(),
                *checks,
                "{model}: {text}"
            );
            let failure = format!("{place}: map lookup key is absent");
            let native = [path.as_str(), "--engine", "native"];
            for (report, output) in [
                apalache(&path, &[]),
                apalache(&path, &["--emitter-facts", "facts"]),
                talia(&native),
            ] {
                let report = report.unwrap_or_else(|| panic!("{model}: {output}"));
                let found = report["jobs"].as_array().unwrap().iter().any(|job| {
                    job["actual"] == "ToolError"
                        && job["error"]
                            .as_str()
                            .is_some_and(|error| error.ends_with(&failure))
                });
                assert!(found, "{model}: {report:#}");
                assert!(!output.contains("emitter fact failed"), "{model}: {output}");
            }
        }
    }

    #[test]
    fn fixed_maps_of_each_key_type_keep_their_apalache_verdicts() {
        if !apalache_available("fixed_maps_of_each_key_type_keep_their_apalache_verdicts") {
            return;
        }
        let holds = [
            ("<structural>", "BoundedHolds", ""),
            ("nonnegative", "BoundedHolds", ""),
            ("two", "Witness", ""),
        ];
        for model in ["int", "enum", "tuple", "string", "nested"] {
            let report = apalache(&format!("{MODELS}/{model}_keys.tal"), &[]);
            let expected = holds.map(|(p, a, e)| (p.to_string(), a.to_string(), e.to_string()));
            assert_eq!(jobs(&report.0), expected, "{model}: {}", report.1);
        }
        let report = apalache(&format!("{MODELS}/unproved_keys.tal"), &[]);
        let failure = "4:30: indexed update is outside the fixed domain".to_string();
        let expected = ["<structural>", "nonnegative"].map(|property| {
            (
                property.to_string(),
                "ToolError".to_string(),
                failure.clone(),
            )
        });
        assert_eq!(jobs(&report.0), expected, "{}", report.1);
    }
}
