use super::*;
use crate::artifact::OperatorSite;

#[derive(Clone, Debug)]
pub(super) struct Message<'a> {
    pub(super) code: u32,
    pub(super) severity: u8,
    pub(super) body: &'a str,
}

pub(super) fn messages(output: &str) -> Vec<Message<'_>> {
    const START: &str = "@!@!@STARTMSG ";
    const END: &str = "@!@!@ENDMSG ";
    let mut found = vec![];
    let mut rest = output;
    while let Some(start) = rest.find(START) {
        rest = &rest[start + START.len()..];
        let Some(header_end) = rest.find(" @!@!@\n") else {
            break;
        };
        let header = &rest[..header_end];
        let Some((code, severity)) = header.split_once(':') else {
            break;
        };
        let Ok(code) = code.parse() else { break };
        let Ok(severity) = severity.parse() else {
            break;
        };
        rest = &rest[header_end + " @!@!@\n".len()..];
        let marker = format!("\n{END}{code} @!@!@");
        let Some(body_end) = rest.find(&marker) else {
            break;
        };
        found.push(Message {
            code,
            severity,
            body: &rest[..body_end],
        });
        rest = &rest[body_end + marker.len()..];
    }
    found
}

pub(super) fn expectation_name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Holds => "Holds",
        Outcome::Counterexample => "Counterexample",
        Outcome::Witness => "Witness",
        Outcome::Unreachable => "Unreachable",
        Outcome::Deadlock => "Deadlock",
    }
}

pub(super) fn classify(
    returncode: Option<i32>,
    timed_out: bool,
    output: &str,
    job: &Job,
) -> (Actual, Option<String>) {
    classify_parsed(returncode, timed_out, &messages(output), job)
}

pub(super) fn classify_parsed(
    returncode: Option<i32>,
    timed_out: bool,
    messages: &[Message<'_>],
    job: &Job,
) -> (Actual, Option<String>) {
    classify_in(returncode, timed_out, messages, job, &[])
}

fn initial_violation_of(body: &str, operator: &str, sites: &[OperatorSite]) -> bool {
    let Some((property, _)) = body
        .strip_prefix("Property ")
        .and_then(|body| body.split_once(" is violated by the initial state:"))
    else {
        return false;
    };
    let Some(rest) = property.strip_prefix("line ") else {
        return property == operator || sites.iter().any(|site| site.name == property);
    };
    let Some((line, rest)) = rest.split_once(", col ") else {
        return false;
    };
    let in_main_module = rest.split_once(" of ").is_some_and(|(_, tail)| {
        tail.strip_prefix("the generated ").unwrap_or(tail) == "module Model"
    });
    in_main_module
        && line
            .parse::<usize>()
            .is_ok_and(|line| sites.iter().any(|site| site.lines.contains(&line)))
}

pub(super) fn classify_in(
    returncode: Option<i32>,
    timed_out: bool,
    messages: &[Message<'_>],
    job: &Job,
    sites: &[OperatorSite],
) -> (Actual, Option<String>) {
    if timed_out {
        return (Actual::Timeout, None);
    }
    let errors: Vec<_> = messages
        .iter()
        .filter(|message| message.severity == 1)
        .collect();
    let codes: Vec<_> = messages.iter().map(|message| message.code).collect();
    if returncode == Some(77) && tautology_parsed(messages, job) {
        return (Actual::Holds, None);
    }
    if returncode == Some(0) && codes.contains(&2193) && codes.contains(&2186) && errors.is_empty()
    {
        return (
            if job.kind == "reach" {
                Actual::Unreachable
            } else {
                Actual::Holds
            },
            None,
        );
    }
    if returncode == Some(75)
        && job
            .config
            .lines()
            .any(|line| line.trim() == "CHECK_DEADLOCK FALSE")
        && errors.iter().filter(|message| message.code == 2115).count() == 1
        && errors
            .iter()
            .all(|message| matches!(message.code, 2115 | 2121))
    {
        return (
            if job.kind == "reach" {
                Actual::Unreachable
            } else {
                Actual::Holds
            },
            None,
        );
    }
    if returncode == Some(11)
        && messages
            .iter()
            .filter(|message| message.code == 2114)
            .count()
            == 1
        && errors
            .iter()
            .all(|message| matches!(message.code, 2114 | 2121))
    {
        return (Actual::Deadlock, None);
    }
    let action_property = job.step && job.kind != "assert" && !job.mapped_assert();
    if returncode == Some(13)
        && job.kind == "temporal"
        && errors.iter().filter(|message| message.code == 2108).count() == 1
        && errors
            .iter()
            .all(|message| matches!(message.code, 2108 | 2121))
        && errors.iter().any(|message| {
            message.code == 2108 && initial_violation_of(message.body, &job.checked_operator, sites)
        })
    {
        return (Actual::Counterexample, None);
    }
    let constant_false = constant_false_parsed(messages, job);
    let refinement_init = returncode == Some(13)
        && job.kind == "refinement"
        && errors
            .iter()
            .any(|message| property_initial_state_violation(message.body));
    if returncode == Some(12)
        || constant_false
        || (returncode == Some(13) && job.step)
        || refinement_init
    {
        let violations: Vec<_> = errors
            .iter()
            .filter(|message| {
                matches!(message.code, 2107 | 2110)
                    || (!action_property && constant_false_named(message.body, job))
                    || (action_property && step_violation(message.body, job))
                    || (job.kind == "refinement" && property_initial_state_violation(message.body))
            })
            .collect();
        if violations.len() == 1
            && errors.iter().all(|message| {
                matches!(message.code, 2107 | 2110 | 2121)
                    || (!action_property && constant_false_named(message.body, job))
                    || (action_property && step_violation(message.body, job))
                    || (job.kind == "refinement" && property_initial_state_violation(message.body))
            })
            && if job.kind == "refinement" && property_initial_state_violation(violations[0].body) {
                true
            } else if action_property {
                step_violation(violations[0].body, job)
            } else {
                invariant_named(violations[0].body, &job.checked_operator)
                    || constant_false_named(violations[0].body, job)
                    || (job.kind == "temporal" && implied_invariant(violations[0].body, job))
            }
        {
            return (
                if job.kind == "reach" {
                    Actual::Witness
                } else {
                    Actual::Counterexample
                },
                None,
            );
        }
    }
    if returncode == Some(13)
        && matches!(job.kind.as_str(), "temporal" | "refinement_fairness")
        && codes.iter().filter(|code| **code == 2116).count() == 1
        && errors
            .iter()
            .all(|message| matches!(message.code, 2116 | 2121 | 2264))
    {
        return (Actual::Counterexample, None);
    }
    let error = errors
        .iter()
        .find_map(|message| tlc_text::located_text(message.body))
        .or_else(|| {
            errors
                .first()
                .map(|message| tlc_text::plain_text(message.body))
        })
        .or_else(|| {
            Some(format!(
                "TLC exited with {}",
                returncode.map_or_else(|| "no status".into(), |code| code.to_string())
            ))
        });
    (Actual::ToolError, error)
}

pub(super) fn tautology_parsed(messages: &[Message<'_>], job: &Job) -> bool {
    let errors = messages
        .iter()
        .filter(|message| message.severity == 1)
        .collect::<Vec<_>>();
    matches!(job.kind.as_str(), "temporal" | "refinement_fairness")
        && errors.len() == 1
        && errors[0].code == 2253
}

fn invariant_named(body: &str, operator: &str) -> bool {
    body.contains(&format!("Invariant {operator} is violated"))
}

pub(super) fn violated_invariant(body: &str) -> Option<&str> {
    let rest = body.strip_prefix("Invariant ")?;
    Some(&rest[..rest.find(" is violated")?])
}

pub(super) fn implied_invariant(body: &str, job: &Job) -> bool {
    violated_invariant(body).is_some_and(|name| {
        !job.config
            .lines()
            .filter_map(shared_tlc::check_line)
            .any(|(kind, names)| kind == "INVARIANTS" && names.contains(&name))
    })
}

fn invariant_false_named(body: &str, operator: &str) -> bool {
    body.contains(&format!("The invariant of {operator} is equal to FALSE"))
        || body.contains(&format!("Invariant {operator} is equal to FALSE"))
}

fn constant_false_named(body: &str, job: &Job) -> bool {
    invariant_false_named(body, &job.checked_operator)
        || (job.kind == "temporal"
            && body.contains(&format!(
                "The property of {} is equal to FALSE",
                job.checked_operator
            )))
}

pub(super) fn property_initial_state_violation(body: &str) -> bool {
    body.contains("Property ") && body.contains(" is violated by the initial state:")
}

pub(super) fn constant_false_parsed(messages: &[Message<'_>], job: &Job) -> bool {
    (!job.step || job.kind == "assert" || job.mapped_assert())
        && messages
            .iter()
            .any(|message| message.severity == 1 && constant_false_named(message.body, job))
}

fn action_property_named(body: &str, operator: &str) -> bool {
    body.contains(&format!("Action property {operator} is violated."))
}

fn step_violation(body: &str, job: &Job) -> bool {
    action_property_named(body, &job.checked_operator)
        || (job.kind == "refinement"
            && body.starts_with("Action property line ")
            && body.contains(" is violated."))
}

pub(super) fn distinct_states(output: &str) -> Option<u64> {
    output
        .lines()
        .filter_map(|line| {
            let prefix = if let Some((prefix, _)) = line.split_once(" distinct states found") {
                prefix
            } else if line.starts_with("Finished computing initial states: ") {
                if let Some((prefix, _)) = line.split_once(" distinct state") {
                    prefix
                } else {
                    line.split_once(" of them distinct")?
                        .0
                        .rsplit_once(" with ")?
                        .1
                }
            } else {
                return None;
            };
            let digits = prefix
                .rsplit_once(char::is_whitespace)
                .map_or(prefix, |(_, value)| value)
                .replace(',', "");
            digits.parse().ok()
        })
        .next_back()
}

pub(super) fn timeout_text(output: &str, limit_mb: usize) -> String {
    if memory_exhausted(output) {
        format!("TLC exceeded its memory limit of {limit_mb} MB")
    } else {
        "Java/TLC timed out and was terminated".into()
    }
}

pub(super) fn memory_exhausted(output: &str) -> bool {
    messages(output)
        .iter()
        .any(|message| message.severity == 1 && matches!(message.code, 1001..=1003))
        || output.lines().any(|line| {
            line.starts_with("java.lang.OutOfMemoryError:")
                || (line.starts_with("Exception in thread ")
                    && line.contains("java.lang.OutOfMemoryError:"))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_tlc_memory_diagnostic_is_not_a_trace_string() {
        assert!(memory_exhausted(
            "@!@!@STARTMSG 1001:1 @!@!@\nOut of memory\n@!@!@ENDMSG 1001 @!@!@"
        ));
        assert!(memory_exhausted(
            "java.lang.OutOfMemoryError: Java heap space"
        ));
        assert!(!memory_exhausted(
            "/\\ value = \"java.lang.OutOfMemoryError: Java heap space\""
        ));
    }
}
