use super::*;
use serde_json::{Value, json};
use std::sync::Mutex;

struct Choice {
    scenario: String,
    setting: &'static str,
    choice: &'static str,
    decided_by: &'static str,
    because: &'static str,
}

const SETTING: &str = "fingerprint scheme";
const EDGE_SETTING: &str = "edge targets";
const DIRECT_SETTING: &str = "direct I/O";
static CHOICES: Mutex<Vec<Choice>> = Mutex::new(Vec::new());

pub(super) fn parts_scheme(scenario: &str, options: &Options, symmetric: bool) -> bool {
    let (parts, decided_by, because) = if options.disabled_optimizations.incremental_state_encoding
    {
        (false, "user", "--disable-opt incremental-state-encoding")
    } else if options.optimize == OptimizeMode::Off {
        if symmetric {
            (
                false,
                "user",
                "--optimize off: the fixed default (symmetry: bytes)",
            )
        } else {
            (true, "user", "--optimize off: the fixed default")
        }
    } else if symmetric {
        (
            false,
            "model text",
            "symmetry: the key is the canonical representative, the parts scheme only adds work",
        )
    } else {
        (
            true,
            "default",
            "no rule of the model text applies: the fixed default",
        )
    };
    let choice = Choice {
        scenario: scenario.to_string(),
        setting: SETTING,
        choice: if parts { "parts" } else { "bytes" },
        decided_by,
        because,
    };
    record(choice);
    parts
}

fn record(choice: Choice) {
    crate::observe::engine_event("optimize_choice", || as_json(&choice));
    CHOICES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .push(choice);
}

pub(super) fn sorted_reason(
    options: &Options,
    _view_witness: bool,
) -> Option<(&'static str, &'static str)> {
    if options.disabled_optimizations.edge_ids_at_once {
        Some(("user", "--disable-opt edge-ids-at-once"))
    } else if options.disabled_optimizations.ram_levels {
        Some((
            "user",
            "--disable-opt ram-levels: the protocol with files from level 0 was asked for",
        ))
    } else if (options.deterministic || options.tlc_parity)
        && options.disabled_optimizations.deterministic_at_once
    {
        Some((
            "user",
            "--disable-opt deterministic-at-once: the sorted protocol numbers the levels",
        ))
    } else {
        None
    }
}

pub(super) fn turned_off_by_deterministic(
    scenario: &str,
    setting: &'static str,
    because: &'static str,
) {
    record(Choice {
        scenario: scenario.to_string(),
        setting,
        choice: "off",
        decided_by: "--deterministic",
        because,
    });
}

pub(super) const BATCH_PUBLICATION_OFF: &str = "it publishes the states of a level in the order that the workers arrive, and --deterministic numbers in the order that one thread finds the states. Run without --deterministic to use it";
pub(super) const PARALLEL_PUBLICATION_OFF: &str = "it prepares the edges in parallel and publishes them in arrival order, and --deterministic numbers in the order that one thread finds the states. Run without --deterministic to use it";

pub(super) fn direct_io_choice(scenario: &str, options: &Options) -> bool {
    let (on, decided_by, because) = if options.disabled_optimizations.direct_io {
        (false, "user", "--disable-opt direct-io")
    } else if options.direct_io && !super::direct_io::AVAILABLE {
        (
            false,
            "default",
            "--direct-io: direct I/O is available on Linux only",
        )
    } else if options.direct_io {
        (true, "user", "--direct-io")
    } else {
        (
            false,
            "default",
            "the files go through the page cache unless --direct-io is given",
        )
    };
    record(Choice {
        scenario: scenario.to_string(),
        setting: DIRECT_SETTING,
        choice: if on { "on" } else { "off" },
        decided_by,
        because,
    });
    on
}

pub(super) fn edge_targets_at_once(scenario: &str, options: &Options, view_witness: bool) -> bool {
    let reason = sorted_reason(options, view_witness);
    let (decided_by, because) = reason.unwrap_or((
        "default",
        "no rule of the model text applies: the new route",
    ));
    record(Choice {
        scenario: scenario.to_string(),
        setting: EDGE_SETTING,
        choice: if reason.is_none() {
            "at once"
        } else {
            "sorted"
        },
        decided_by,
        because,
    });
    reason.is_none()
}

const NUMBERING_SETTING: &str = "deterministic numbering";

pub(super) fn numbering_choice(scenario: &str, options: &Options, at_once_engine: bool) {
    let reason = sorted_reason(options, false);
    let (choice, decided_by, because) = match reason {
        Some((decided_by, reason)) => ("sorted", decided_by, reason),
        None if !at_once_engine => (
            "sorted",
            "model text",
            "this build has no seen set on disk: the sorted protocol numbers the levels",
        ),
        None if options
            .budget
            .as_ref()
            .is_some_and(|budget| budget.deadline.is_some()) =>
        {
            (
                "at join",
                "default",
                "no rule of the model text applies: each level is numbered in discovery order at its join. A deadline (--max-millis) makes the output depend on the time; --deterministic gives the same numbering of the states that were found",
            )
        }
        None => (
            "at join",
            "default",
            "no rule of the model text applies: each level is numbered in discovery order at its join",
        ),
    };
    record(Choice {
        scenario: scenario.to_string(),
        setting: NUMBERING_SETTING,
        choice,
        decided_by,
        because,
    });
}

fn as_json(choice: &Choice) -> Value {
    json!({
        "scenario": choice.scenario,
        "setting": choice.setting,
        "choice": choice.choice,
        "decided_by": choice.decided_by,
        "because": choice.because,
    })
}

pub fn optimize_choices() -> Vec<Value> {
    CHOICES
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .iter()
        .map(as_json)
        .collect()
}

pub fn optimize_lines() -> Vec<String> {
    lines_of(&CHOICES.lock().unwrap_or_else(|e| e.into_inner()))
}

fn lines_of(choices: &[Choice]) -> Vec<String> {
    let several = choices
        .iter()
        .any(|choice| choice.scenario != choices[0].scenario);
    let mut lines: Vec<String> = Vec::new();
    for choice in choices {
        let named = if several {
            format!("{}: ", choice.scenario)
        } else {
            String::new()
        };
        let line = format!(
            "optimize: {named}{} = {} (decided by {}: {})",
            choice.setting, choice.choice, choice.decided_by, choice.because
        );
        if !lines.contains(&line) {
            lines.push(line);
        }
    }
    lines
}

#[cfg(test)]
mod tests {
    use super::*;

    fn choice(scenario: &str, decided_by: &'static str) -> Choice {
        Choice {
            scenario: scenario.into(),
            setting: SETTING,
            choice: "bytes",
            decided_by,
            because: "symmetry",
        }
    }

    #[test]
    fn the_scenario_is_named_only_when_there_are_several() {
        let one = [choice("main", "model text"), choice("main", "model text")];
        assert_eq!(
            lines_of(&one),
            vec![
                "optimize: fingerprint scheme = bytes (decided by model text: symmetry)"
                    .to_string()
            ]
        );
        let two = [choice("small", "model text"), choice("large", "model text")];
        assert_eq!(
            lines_of(&two),
            vec![
                "optimize: small: fingerprint scheme = bytes (decided by model text: symmetry)"
                    .to_string(),
                "optimize: large: fingerprint scheme = bytes (decided by model text: symmetry)"
                    .to_string(),
            ]
        );
    }

    #[test]
    fn the_deciders_apply_in_order() {
        let mut options = Options::default();
        assert!(parts_scheme("t-default", &options, false));
        assert!(!parts_scheme("t-symmetry", &options, true));
        options.optimize = OptimizeMode::Off;
        assert!(parts_scheme("t-off", &options, false));
        assert!(!parts_scheme("t-off-symmetry", &options, true));
        options.disabled_optimizations.incremental_state_encoding = true;
        assert!(!parts_scheme("t-forced", &options, false));
        let by = |scenario: &str| {
            optimize_choices()
                .into_iter()
                .find(|choice| choice["scenario"] == scenario)
                .map(|choice| choice["decided_by"].as_str().unwrap().to_string())
                .unwrap()
        };
        assert_eq!(by("t-default"), "default");
        assert_eq!(by("t-symmetry"), "model text");
        assert_eq!(by("t-off"), "user");
        assert_eq!(by("t-forced"), "user");
    }

    #[test]
    fn the_edge_target_deciders_apply_in_order() {
        let find = |scenario: &str| {
            optimize_choices()
                .into_iter()
                .find(|choice| choice["scenario"] == scenario && choice["setting"] == EDGE_SETTING)
                .unwrap()
        };
        let mut options = Options::default();
        assert!(edge_targets_at_once("e-default", &options, false));
        assert_eq!(find("e-default")["decided_by"], "default");
        assert_eq!(find("e-default")["choice"], "at once");
        options.deterministic = true;
        assert!(edge_targets_at_once("e-det", &options, false));
        assert_eq!(find("e-det")["decided_by"], "default");
        options.deterministic = false;
        options.tlc_parity = true;
        assert!(edge_targets_at_once("e-parity", &options, false));
        options.disabled_optimizations.deterministic_at_once = true;
        assert!(!edge_targets_at_once("e-parity-off", &options, false));
        assert_eq!(find("e-parity-off")["decided_by"], "user");
        assert!(
            find("e-parity-off")["because"]
                .as_str()
                .unwrap()
                .contains("deterministic-at-once")
        );
        options.disabled_optimizations.deterministic_at_once = false;
        options.stop_at_first = true;
        options.tlc_parity = false;
        options.deterministic = true;
        assert!(edge_targets_at_once("e-stop", &options, false));
        assert_eq!(find("e-stop")["decided_by"], "default");
        options.stop_at_first = false;
        options.budget = Some(Arc::new(
            crate::budget::Budget::new(Some(100), Some(1000)).unwrap(),
        ));
        assert!(edge_targets_at_once("e-budget", &options, false));
        assert_eq!(find("e-budget")["decided_by"], "default");
        options.budget = None;
        options.deterministic = false;
        options.tlc_parity = false;
        options.graph = true;
        assert!(edge_targets_at_once("e-graph", &options, false));
        assert_eq!(find("e-graph")["decided_by"], "default");
        options.graph = false;
        assert!(edge_targets_at_once("e-view", &options, true));
        assert_eq!(find("e-view")["choice"], "at once");
        options.deterministic = true;
        options.disabled_optimizations.edge_ids_at_once = true;
        assert!(!edge_targets_at_once("e-user", &options, true));
        assert_eq!(find("e-user")["decided_by"], "user");
        assert!(
            find("e-user")["because"]
                .as_str()
                .unwrap()
                .contains("edge-ids-at-once")
        );
    }

    #[test]
    fn direct_io_is_off_unless_the_user_asks() {
        let find = |scenario: &str| {
            optimize_choices()
                .into_iter()
                .find(|choice| {
                    choice["scenario"] == scenario && choice["setting"] == DIRECT_SETTING
                })
                .unwrap()
        };
        let mut options = Options::default();
        assert!(!direct_io_choice("d-default", &options));
        assert_eq!(find("d-default")["choice"], "off");
        assert_eq!(find("d-default")["decided_by"], "default");
        options.direct_io = true;
        let on = direct_io_choice("d-flag", &options);
        assert_eq!(on, super::super::direct_io::AVAILABLE);
        if on {
            assert_eq!(find("d-flag")["choice"], "on");
            assert_eq!(find("d-flag")["decided_by"], "user");
        }
        options.disabled_optimizations.direct_io = true;
        assert!(!direct_io_choice("d-both", &options));
        assert_eq!(find("d-both")["choice"], "off");
        assert_eq!(find("d-both")["decided_by"], "user");
    }
}
