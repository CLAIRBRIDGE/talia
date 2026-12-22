use super::*;
use std::time::Duration;

const MAX_TIMEOUT_SECONDS: u64 = 600;

pub(super) fn list() -> Value {
    let mut tools = core_list();
    if let (Some(tools), Value::Array(more)) = (tools.as_array_mut(), views::list()) {
        tools.extend(more);
    }
    if let (Some(tools), Value::Array(more)) = (tools.as_array_mut(), session_list()) {
        tools.extend(more);
    }
    tools
}

fn session_list() -> Value {
    let page = json!({
        "type": "integer",
        "minimum": 1,
        "description": "The id of an open page from views. Leave it out to use the page the person used last.",
    });
    json!([
        {
            "name": "open",
            "title": "Open a model",
            "description": "Opens a .tal file as the model of this session, in place of the model \
                open now, and gives its index as model does. The person's page reloads to show it. \
                The path is taken under the root of the session, the folder that talia mcp was \
                started in (or the folder of its model, or --root): a path outside it, a file that \
                is not a regular .tal file, or a file of more than 4 MiB is refused. A model that \
                does not parse or check gives its diagnostics, and the session keeps the model it \
                had.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "path": { "type": "string", "description": "The .tal file, relative to the root or absolute under it." },
                },
                "required": ["path"],
                "additionalProperties": false,
            },
        },
        {
            "name": "select_trace",
            "title": "Select a trace",
            "description": "Puts the counterexample trace of one job of the last check on the \
                person's page, at its last step, so that the sequence and timeline views and \
                focus_step show it. job is the name of the check, as in the report; scenario \
                picks one when the check runs in several. A job that holds has no trace. Gives \
                the views after the page shows it: path names the check and the step on show.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "job": { "type": "string", "description": "The check, as property in the report of check." },
                    "scenario": { "type": "string", "description": "The scenario of the job, when the check runs in several." },
                    "page": page,
                },
                "required": ["job"],
                "additionalProperties": false,
            },
        },
        {
            "name": "focus_step",
            "title": "Focus a step",
            "description": "Moves the person's page to one step of the trace that select_trace put \
                on show, as a click on that step does: the state, the changes and the views follow \
                it. Step 0 is the initial state. Gives the views after the page moves.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "step": { "type": "integer", "minimum": 0, "description": "The index of the step, 0 for the initial state." },
                    "page": page,
                },
                "required": ["step"],
                "additionalProperties": false,
            },
        },
    ])
}

fn core_list() -> Value {
    let names = |what: &str| {
        json!({
            "type": "array",
            "items": { "type": "string" },
            "description": what,
        })
    };
    json!([
        {
            "name": "model",
            "title": "Model",
            "description": "An index of the model: its source files, the scenarios and checks \
                that check takes, the state variables, the actions, and the states of each diagram \
                on the page, each with its file and line. Read the source files for the \
                conditions, the updates and the bodies of the checks. A file that does not parse \
                or check gives diagnostics in place of the index.",
            "inputSchema": { "type": "object", "properties": {}, "additionalProperties": false },
            "annotations": { "readOnlyHint": true },
        },
        {
            "name": "check",
            "title": "Check",
            "description": "Runs the checks and gives the talia-check-v1 report: one job for each \
                check with its result, and a trace for a check that fails. Without scenario and \
                property, every job runs. The search stops after timeout_seconds, 60 by default; \
                a failure found before the stop is still a result. As talia check does, the \
                native search keeps a 128-bit fingerprint of each state it has seen, and the \
                warning fingerprint_collision gives a fixed-domain reference calculation, not a \
                probability of error for this run. One check \
                runs at a time; a second one while it runs gives busy.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "scenario": names("Run only the jobs of these scenarios."),
                    "property": names("Run only the jobs of these checks."),
                    "timeout_seconds": {
                        "type": "integer",
                        "minimum": 1,
                        "maximum": MAX_TIMEOUT_SECONDS,
                        "description": "Stop the check after this many seconds. Default 60.",
                    },
                    "max_states": {"type": "integer", "minimum": 1, "description": "Stop after this many stored states across the check. Native engine only."},
                    "deterministic": {"type": "boolean", "default": false, "description": "Use repeatable state numbering and traces unless stopped by time. Native engine only."},
                    "exact": {
                        "type": "boolean",
                        "default": false,
                        "description": "Keep each seen state in full and compare full states, \
                            as talia check --exact. No collision is possible; it takes more \
                            memory. Default false: fingerprints. A check of liveness, or under \
                            a view that is not proved safe, keeps full states by itself, and \
                            clauses says why. Native engine only.",
                    },
                },
                "additionalProperties": false,
            },
            "annotations": { "readOnlyHint": true },
        },
        {
            "name": "page",
            "title": "Page",
            "description": "The address of the workbench page of this session. The page shows the \
                same model to the person; give them the address.",
            "inputSchema": { "type": "object", "properties": {}, "additionalProperties": false },
            "annotations": { "readOnlyHint": true },
        },
    ])
}

pub(super) fn call(
    session: &Session,
    name: &str,
    arguments: Option<&Value>,
) -> Result<Value, (i64, String)> {
    let arguments = match arguments {
        None | Some(Value::Null) => serde_json::Map::new(),
        Some(Value::Object(arguments)) => arguments.clone(),
        Some(_) => {
            return Ok(text(
                "the tool arguments must be a JSON object".into(),
                true,
            ));
        }
    };
    if let Some(result) = views::call(session, name, &arguments) {
        return Ok(result);
    }
    if matches!(name, "model" | "check" | "select_trace" | "focus_step") && !session.app.has_model()
    {
        return Ok(open::no_model(session));
    }
    match name {
        "open" => Ok(open::call(session, &arguments)),
        "select_trace" => Ok(trace::select(session, &arguments)),
        "focus_step" => Ok(trace::focus(session, &arguments)),
        "model" => {
            if let Some(field) = arguments.keys().next() {
                return Ok(text(
                    format!("model takes no argument, not {field:?}"),
                    true,
                ));
            }
            let body = session.app.model_json();
            Ok(match index::model_index(&body) {
                Some(index) => text(index.to_string(), false),
                None => text(body, true),
            })
        }
        "check" => {
            if let Some(field) = arguments.keys().find(|field| {
                !matches!(
                    field.as_str(),
                    "scenario"
                        | "property"
                        | "timeout_seconds"
                        | "exact"
                        | "max_states"
                        | "deterministic"
                )
            }) {
                return Ok(text(format!("check has no argument {field:?}"), true));
            }
            let mut arguments = arguments;
            let exact = match arguments.remove("exact") {
                None => false,
                Some(Value::Bool(exact)) => exact,
                Some(value) => {
                    let message = format!("exact must be true or false, not {value}");
                    return Ok(text(message, true));
                }
            };
            let deterministic = match arguments.remove("deterministic") {
                None => None,
                Some(Value::Bool(value)) => Some(value),
                Some(value) => {
                    return Ok(text(
                        format!("deterministic must be true or false, not {value}"),
                        true,
                    ));
                }
            };
            let max_states = match arguments.remove("max_states") {
                None => None,
                Some(value) => match value.as_u64() {
                    Some(n @ 1..) => Some(n),
                    _ => {
                        return Ok(text(
                            format!("max_states must be a positive integer, not {value}"),
                            true,
                        ));
                    }
                },
            };
            let timeout = match arguments.remove("timeout_seconds") {
                None => serve::CHECK_TIMEOUT,
                Some(value) => match value.as_u64() {
                    Some(seconds @ 1..=MAX_TIMEOUT_SECONDS) => Duration::from_secs(seconds),
                    _ => {
                        return Ok(text(
                            format!(
                                "timeout_seconds must be an integer from 1 through \
                                 {MAX_TIMEOUT_SECONDS}, not {value}"
                            ),
                            true,
                        ));
                    }
                },
            };
            let revision = session.app.revision();
            let (status, body) = session.app.check_json(
                &Value::Object(arguments).to_string(),
                timeout,
                serve::Asker::Agent {
                    exact,
                    max_states,
                    deterministic,
                },
            );
            if status == 200
                && let Ok(report) = serde_json::from_str::<Value>(&body)
            {
                *session.last_check.lock().unwrap() = Some((revision, report));
            }
            Ok(text(body, status != 200))
        }
        "page" => {
            if let Some(field) = arguments.keys().next() {
                return Ok(text(format!("page takes no argument, not {field:?}"), true));
            }
            Ok(text(json!({ "url": session.page }).to_string(), false))
        }
        _ => Err((-32602, format!("unknown tool {name:?}"))),
    }
}

pub(super) fn text(text: String, error: bool) -> Value {
    json!({ "content": [{ "type": "text", "text": text }], "isError": error })
}
