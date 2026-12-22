use super::*;

pub(super) fn step_error(
    stage: &str,
    message: &str,
    source: Option<&crate::ast::Span>,
    status: u16,
) -> (u16, String) {
    (status, {
        #[derive(Serialize)]
        struct StepError<'a> {
            protocol: &'static str,
            diagnostics: [Diagnostic<'a>; 1],
        }
        json(&StepError {
            protocol: PROTOCOL,
            diagnostics: [diagnostic(stage, message, source)],
        })
    })
}

pub(super) fn state_wire<'a>(
    explorer: &explore::Explorer<'a>,
    names: &crate::modules::NameTable,
    id: usize,
    state: &explore::State<'a>,
) -> StateWire {
    let values = explorer
        .state_values(state)
        .into_iter()
        .map(|(name, mut value)| {
            trace::translate_value_names(&mut value, names);
            NamedValue {
                name: names.display(&name).into(),
                value,
            }
        })
        .collect();
    StateWire {
        id: id.to_string(),
        values,
    }
}

pub(super) fn step_start_json(
    cache: &RevisionCache,
    body: &str,
    session: &Mutex<Option<StepSession>>,
) -> (u16, String) {
    #[derive(Deserialize)]
    struct StartRequest {
        scenario: String,
    }
    let Ok(StartRequest { scenario }) = serde_json::from_str(body) else {
        return step_error("request", "step start needs a scenario string", None, 400);
    };
    let snapshot = cache.snapshot();
    let (checked, model) = match compile_native(&snapshot) {
        Ok(value) => value,
        Err((stage, message, source)) => {
            return step_error(&stage, &message, source.as_ref(), 422);
        }
    };
    let jobs = match crate::plan::jobs(checked) {
        Ok(jobs) => jobs,
        Err(error) => return step_error("compile", &error.message, Some(&error.span), 422),
    };
    let matching = jobs
        .iter()
        .filter(|job| {
            checked.names.short(&job.scenario) == scenario
                || checked.names.qualified(&job.scenario) == scenario
        })
        .map(|job| job.scenario.clone())
        .collect::<std::collections::BTreeSet<_>>();
    let mut matching = matching.into_iter();
    let first = matching.next();
    let second = matching.next();
    let internal_scenario = match (first, second) {
        (Some(scenario), None) => scenario,
        (None, _) => return step_error("request", "unknown scenario", None, 422),
        (Some(first), Some(second)) => {
            let mut choices = vec![
                checked.names.qualified(&first).to_string(),
                checked.names.qualified(&second).to_string(),
            ];
            choices.extend(matching.map(|name| checked.names.qualified(&name).to_string()));
            return step_error(
                "request",
                &format!(
                    "ambiguous scenario {scenario:?}; use one of: {}",
                    choices.join(", ")
                ),
                None,
                422,
            );
        }
    };
    let arena = crate::explore::ValueArena::default();
    let explorer = explore::Explorer::new(model, checked, &arena);
    let states = match explorer.initial_states(&internal_scenario) {
        Ok(states) => states,
        Err(error) => return step_error("explore", &error.message, Some(&error.source), 422),
    };
    let rendered = states
        .iter()
        .enumerate()
        .map(|(id, state)| state_wire(&explorer, &checked.names, id, state))
        .collect::<Vec<_>>();
    let states: Vec<_> = states.iter().map(explore::State::store).collect();
    *session.lock().unwrap() = Some(StepSession {
        identity: Arc::new(()),
        scenario: internal_scenario,
        state_ids: {
            let mut ids = std::collections::HashMap::new();
            for (id, state) in states.iter().enumerate() {
                ids.entry(state.clone()).or_insert(id);
            }
            ids
        },
        states,
        source_revision: snapshot.revision,
    });
    (200, {
        #[derive(Serialize)]
        struct Start<'a> {
            protocol: &'static str,
            scenario: &'a str,
            states: &'a [StateWire],
            diagnostics: [(); 0],
        }
        json(&Start {
            protocol: PROTOCOL,
            scenario: &scenario,
            states: &rendered,
            diagnostics: [],
        })
    })
}

pub(super) fn step_successors_json(
    cache: &RevisionCache,
    body: &str,
    session: &Mutex<Option<StepSession>>,
) -> (u16, String) {
    step_successors_json_with(cache, body, session, || {})
}

fn step_successors_json_with(
    cache: &RevisionCache,
    body: &str,
    session: &Mutex<Option<StepSession>>,
    before_commit: impl FnOnce(),
) -> (u16, String) {
    #[derive(Deserialize)]
    struct SuccessorsRequest {
        state: String,
    }
    let Ok(SuccessorsRequest { state: state_id }) = serde_json::from_str(body) else {
        return step_error(
            "request",
            "step successors needs a state id string",
            None,
            400,
        );
    };
    let Ok(state_id) = state_id.parse::<usize>() else {
        return step_error("request", "invalid state id", None, 400);
    };
    let snapshot = cache.snapshot();
    let (identity, scenario, state) = {
        let guard = session.lock().unwrap();
        let Some(session) = guard.as_ref() else {
            return step_error("request", "start a stepping session first", None, 409);
        };
        if session.source_revision != snapshot.revision {
            return step_error(
                "request",
                "source changed; restart the stepping session",
                None,
                409,
            );
        }
        let Some(state) = session.states.get(state_id) else {
            return step_error("request", "unknown state id", None, 404);
        };
        (
            session.identity.clone(),
            session.scenario.clone(),
            state.clone(),
        )
    };
    let (checked, model) = match compile_native(&snapshot) {
        Ok(value) => value,
        Err((stage, message, source)) => {
            return step_error(&stage, &message, source.as_ref(), 422);
        }
    };
    let arena = crate::explore::ValueArena::default();
    let explorer = explore::Explorer::new(model, checked, &arena);
    let state = state.load(&arena);
    let transitions = match explorer.steps(&scenario, &state) {
        Ok(transitions) => transitions,
        Err(error) => return step_error("explore", &error.message, Some(&error.source), 422),
    };
    let action_status = match explorer.step_action_status(&scenario, &state) {
        Ok(status) => status,
        Err(error) => return step_error("explore", &error.message, Some(&error.source), 422),
    };
    before_commit();
    let mut guard = session.lock().unwrap();
    let Some(session) = guard.as_mut() else {
        return step_error("request", "stepping session ended", None, 409);
    };
    if !Arc::ptr_eq(&session.identity, &identity)
        || session.source_revision != snapshot.revision
        || cache.snapshot().revision != snapshot.revision
    {
        return step_error(
            "request",
            "stepping session changed; restart the request",
            None,
            409,
        );
    }
    #[derive(Serialize)]
    struct Argument {
        name: String,
        value: trace::Value,
    }
    #[derive(Serialize)]
    struct Transition {
        action: String,
        arguments: Vec<Argument>,
        source: crate::ast::Span,
        changes: Vec<trace::Change>,
        successor: String,
    }
    let rendered = transitions
        .into_iter()
        .map(|transition| {
            let stored = transition.successor.store();
            let successor_id = session.state_ids.get(&stored).copied().unwrap_or_else(|| {
                let id = session.states.len();
                session.states.push(stored.clone());
                session.state_ids.insert(stored, id);
                id
            });
            let arguments = transition
                .named_arguments(&explorer)
                .map(|(name, value)| {
                    let mut value = explore::trace_value(&explorer, value);
                    trace::translate_value_names(&mut value, &checked.names);
                    Argument {
                        name: name.into(),
                        value,
                    }
                })
                .collect();
            let mut changes =
                explore::state_changes(&explorer, Some(&state), &transition.successor).to_vec();
            for change in &mut changes {
                trace::translate_change(change, &checked.names);
            }
            Transition {
                action: checked
                    .names
                    .display(transition.action_name(&explorer))
                    .into(),
                arguments,
                source: (*transition.source).clone(),
                changes,
                successor: successor_id.to_string(),
            }
        })
        .collect::<Vec<_>>();
    #[derive(Serialize)]
    struct BlockedWire {
        action: String,
        guards: Vec<crate::ast::Span>,
    }
    let step_takes: std::collections::BTreeMap<String, bool> = action_status
        .step_takes
        .into_iter()
        .map(|(name, value)| (checked.names.display(&name).into(), value))
        .collect();
    let blocked = action_status
        .blocked
        .into_iter()
        .map(|item| BlockedWire {
            action: checked.names.display(&item.action).into(),
            guards: item.guards,
        })
        .collect::<Vec<_>>();
    (200, {
        #[derive(Serialize)]
        struct Successors<'a> {
            protocol: &'static str,
            state: String,
            transitions: &'a [Transition],
            step_takes: &'a std::collections::BTreeMap<String, bool>,
            #[serde(skip_serializing_if = "<[BlockedWire]>::is_empty")]
            blocked: &'a [BlockedWire],
            diagnostics: [(); 0],
        }
        json(&Successors {
            protocol: PROTOCOL,
            state: state_id.to_string(),
            transitions: &rendered,
            step_takes: &step_takes,
            blocked: &blocked,
            diagnostics: [],
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stale_successors_do_not_enter_a_restarted_session() {
        let cache = RevisionCache::new(vec![PathBuf::from(
            "examples/public/drafts/handshake-execution.tal",
        )]);
        let session = Mutex::new(None);
        assert_eq!(
            step_start_json(&cache, r#"{"scenario":"main"}"#, &session).0,
            200
        );
        let original_identity = session.lock().unwrap().as_ref().unwrap().identity.clone();
        let (status, response) =
            step_successors_json_with(&cache, r#"{"state":"0"}"#, &session, || {
                assert_eq!(
                    step_start_json(&cache, r#"{"scenario":"main"}"#, &session).0,
                    200
                );
            });
        assert_eq!(status, 409, "{response}");
        let guard = session.lock().unwrap();
        let replacement = guard.as_ref().unwrap();
        assert!(!Arc::ptr_eq(&original_identity, &replacement.identity));
        assert_eq!(replacement.states.len(), 1);
        assert_eq!(replacement.state_ids.len(), 1);
    }

    #[test]
    fn a_walk_names_module_values_as_a_check_report_does() {
        let cache = RevisionCache::new(vec![PathBuf::from(
            "examples/public/drafts/simple-execution.tal",
        )]);
        let session = Mutex::new(None);
        let (status, start) = step_start_json(&cache, r#"{"scenario":"two_workers"}"#, &session);
        assert_eq!(status, 200, "{start}");
        assert!(start.contains(r#""value":"Publish""#), "{start}");
        let (status, next) = step_successors_json(&cache, r#"{"state":"0"}"#, &session);
        assert_eq!(status, 200, "{next}");
        assert!(!start.contains("Simple__"), "{start}");
        assert!(!next.contains("Simple__"), "{next}");
    }

    #[test]
    fn source_edits_during_successor_exploration_are_rejected() {
        let directory =
            std::env::temp_dir().join(format!("talia-stale-step-{}", std::process::id()));
        fs::create_dir_all(&directory).unwrap();
        let entry = directory.join("main.tal");
        let source = "state x: Int\ninit { x = 0 }\nstep { next { x' = 1 } }\nspec main {}\n";
        fs::write(&entry, source).unwrap();
        let cache = RevisionCache::new(vec![entry.clone()]);
        let session = Mutex::new(None);
        assert_eq!(
            step_start_json(&cache, r#"{"scenario":"main"}"#, &session).0,
            200
        );
        let (status, response) =
            step_successors_json_with(&cache, r#"{"state":"0"}"#, &session, || {
                fs::write(&entry, format!("{source}# source revision changed\n")).unwrap();
            });
        assert_eq!(status, 409, "{response}");
        assert_eq!(session.lock().unwrap().as_ref().unwrap().states.len(), 1);
        fs::remove_dir_all(directory).unwrap();
    }
}
