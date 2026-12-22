use super::*;

impl Report {
    pub(super) fn group_counts(&self, members: &[&JobReport], paint: Paint) -> GroupCounts {
        struct EngineCounts<'a> {
            engine: &'a str,
            states: Option<u64>,
            transitions: Option<usize>,
            bound: Option<usize>,
        }
        let mut engines: Vec<EngineCounts<'_>> = Vec::new();
        let mut sites = None;
        for job in members {
            if engines.iter().any(|counts| counts.engine == job.engine) {
                continue;
            }
            let runs = members
                .iter()
                .filter(|candidate| candidate.engine == job.engine)
                .copied()
                .collect::<Vec<_>>();
            let reference = runs
                .iter()
                .find(|candidate| {
                    candidate.property == "<structural>" && candidate.states.is_some()
                })
                .or_else(|| runs.iter().find(|candidate| candidate.states.is_some()))
                .copied();
            if sites.is_none()
                && let Some(reference) = reference
                && reference
                    .transitions
                    .is_some_and(|transitions| transitions >= 10_000)
                && !reference.transitions_by_site.is_empty()
            {
                sites = Some(
                    reference
                        .transitions_by_site
                        .iter()
                        .take(3)
                        .map(|site| {
                            format!(
                                "{} {} {} ({:.0}%)",
                                paint.dim(&format!(
                                    "{}:{}",
                                    short_file(&site.location.file),
                                    site.location.line
                                )),
                                match site.kind {
                                    TransitionSiteKind::Choose => "choose",
                                    TransitionSiteKind::Action => "action",
                                },
                                self.names.display(&site.name),
                                site.percent
                            )
                        })
                        .collect::<Vec<_>>()
                        .join(", "),
                );
            }
            engines.push(EngineCounts {
                engine: job.engine.as_str(),
                states: reference.and_then(|job| job.states),
                transitions: reference.and_then(|job| job.transitions),
                bound: runs.iter().find_map(|candidate| candidate.bound),
            });
        }
        let names = |engines: &[&EngineCounts<'_>]| {
            joined_names(
                &engines
                    .iter()
                    .map(|counts| counts.engine)
                    .collect::<Vec<_>>(),
            )
        };
        let with_states = engines
            .iter()
            .filter(|counts| counts.states.is_some())
            .collect::<Vec<_>>();
        let header = if with_states.is_empty() {
            let all = engines.iter().collect::<Vec<_>>();
            match engines.iter().find_map(|counts| counts.bound) {
                Some(bound)
                    if engines
                        .iter()
                        .filter_map(|counts| counts.bound)
                        .all(|candidate| candidate == bound) =>
                {
                    let agreement = if all.len() > 1 { " agree" } else { "" };
                    format!(": bounded to length {bound} ({}{agreement})", names(&all))
                }
                None => format!(" ({})", names(&all)),
                Some(_) => format!(
                    ": {}",
                    engines
                        .iter()
                        .filter_map(|counts| counts
                            .bound
                            .map(|bound| format!("bounded to length {bound} ({})", counts.engine)))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            }
        } else if with_states
            .iter()
            .all(|counts| counts.states == with_states[0].states)
        {
            let with_transitions = with_states
                .iter()
                .filter(|counts| counts.transitions.is_some())
                .copied()
                .collect::<Vec<_>>();
            let transitions_agree = with_transitions.is_empty()
                || with_transitions
                    .iter()
                    .all(|counts| counts.transitions == with_transitions[0].transitions);
            if with_states.len() > 1 && transitions_agree {
                let transitions = with_transitions.first().map_or_else(String::new, |counts| {
                    format!(
                        ", {}",
                        counted(counts.transitions.unwrap() as u64, "transition")
                    )
                });
                format!(
                    ": {}{transitions} ({} agree)",
                    counted(with_states[0].states.unwrap(), "state"),
                    names(&with_states)
                )
            } else if with_states.len() > 1 {
                format!(
                    ": {}",
                    with_states
                        .iter()
                        .flat_map(|counts| {
                            let mut values = vec![format!(
                                "{} ({})",
                                counted(counts.states.unwrap(), "state"),
                                counts.engine
                            )];
                            if let Some(transitions) = counts.transitions {
                                values.push(format!(
                                    "{} ({})",
                                    counted(transitions as u64, "transition"),
                                    counts.engine
                                ));
                            }
                            values
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            } else {
                let transitions = with_states[0]
                    .transitions
                    .map_or_else(String::new, |value| {
                        format!(", {}", counted(value as u64, "transition"))
                    });
                format!(
                    ": {}{transitions} ({})",
                    counted(with_states[0].states.unwrap(), "state"),
                    with_states[0].engine
                )
            }
        } else {
            format!(
                ": {}",
                with_states
                    .iter()
                    .map(|counts| {
                        let transitions = counts
                            .transitions
                            .map(|value| format!(", {}", counted(value as u64, "transition")))
                            .unwrap_or_default();
                        format!(
                            "{}{transitions} ({})",
                            counted(counts.states.unwrap(), "state"),
                            counts.engine
                        )
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        GroupCounts {
            header,
            states: engines
                .iter()
                .map(|counts| (counts.engine.to_string(), counts.states))
                .collect(),
            sites,
        }
    }
}

pub(super) fn counted(value: u64, noun: &str) -> String {
    if value == 1 {
        format!("1 {noun}")
    } else {
        format!("{} {noun}s", grouped(value))
    }
}

fn joined_names(names: &[&str]) -> String {
    match names {
        [] => String::new(),
        [name] => (*name).into(),
        [left, right] => format!("{left} and {right}"),
        _ => format!(
            "{} and {}",
            names[..names.len() - 1].join(", "),
            names[names.len() - 1]
        ),
    }
}

pub(super) struct GroupCounts {
    pub(super) header: String,
    pub(super) states: Vec<(String, Option<u64>)>,
    pub(super) sites: Option<String>,
}

pub(super) fn grouped(value: u64) -> String {
    let digits = value.to_string();
    let mut result = String::with_capacity(digits.len() + digits.len() / 3);
    for (index, character) in digits.chars().enumerate() {
        if index > 0 && (digits.len() - index).is_multiple_of(3) {
            result.push(',');
        }
        result.push(character);
    }
    result
}
