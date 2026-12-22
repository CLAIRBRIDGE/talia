use super::*;

pub(super) fn classify_apalache(
    result: &CommandResult,
    job: &Job,
    runtime_checks: &[crate::artifact::RuntimeCheck],
) -> (Actual, Option<String>) {
    if result.timed_out {
        return (
            Actual::Timeout,
            Some("Apalache timed out and was terminated".into()),
        );
    }
    if let Some(limit_mb) = result.memory_limit_mb
        && (result.output.lines().any(apalache_memory_line)
            || (result.os_memory_limit && !result.interrupted && result.signal == Some(SIGKILL)))
    {
        return (
            Actual::Timeout,
            Some(format!(
                "Apalache exceeded its memory limit of {limit_mb} MB"
            )),
        );
    }
    if result.returncode == Some(12)
        && let Some(invariant) = apalache_violated_invariant(&result.output, job)
        && let Some(check) = runtime_checks
            .iter()
            .find(|check| check.invariant == invariant)
    {
        return (Actual::ToolError, Some(check.message.clone()));
    }
    if result.returncode == Some(0) {
        return (
            if job.kind == "reach" {
                Actual::BoundedUnreachable
            } else {
                Actual::BoundedHolds
            },
            None,
        );
    }
    if result.returncode == Some(12)
        && result.output.contains("Found a deadlock")
        && result.output.contains("State 0:")
    {
        return (Actual::Deadlock, None);
    }
    if result.returncode == Some(12)
        && result.output.contains("The outcome is: Error")
        && (result.output.contains("state invariant")
            || (job.step && result.output.contains("action invariant")))
        && result.output.contains("violated")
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
    let error = result
        .output
        .lines()
        .find(|line| {
            line.contains("type input error")
                || line.contains("Annotation required")
                || line.contains("Unsupported")
                || line.contains("Assignment error:")
                || line.contains("Configuration error:")
        })
        .or_else(|| result.output.lines().find(|line| line.contains(" E@")))
        .map(|line| line.trim().to_string())
        .unwrap_or_else(|| {
            format!(
                "Apalache exited with {}",
                result
                    .returncode
                    .map_or_else(|| "no status".into(), |code| code.to_string())
            )
        });
    (Actual::ToolError, Some(error))
}

fn apalache_memory_line(line: &str) -> bool {
    let error = line
        .strip_prefix("Exception in thread \"")
        .and_then(|rest| rest.split_once("\" "))
        .map_or(line, |(_, error)| error);
    line.starts_with("Ran out of heap memory")
        || error.starts_with("java.lang.OutOfMemoryError:")
        || error == "java.lang.OutOfMemoryError"
}

pub(super) fn apalache_violated_invariant<'a>(output: &str, job: &'a Job) -> Option<&'a str> {
    let index = output.lines().find_map(|line| {
        let (_, suffix) = line.split_once("state invariant ")?;
        let (index, _) = suffix.split_once(" violated.")?;
        index.parse::<usize>().ok()
    })?;
    let invariants = job
        .config
        .lines()
        .filter_map(|line| {
            line.strip_prefix("INVARIANT ")
                .or_else(|| line.strip_prefix("INVARIANTS "))
        })
        .flat_map(str::split_whitespace)
        .collect::<Vec<_>>();
    if let Some(invariant) = invariants.get(index).copied() {
        return Some(invariant);
    }
    let mut conditions = BTreeMap::new();
    let mut current = None;
    for line in output.lines() {
        if let Some((_, rest)) = line.split_once("verification conditions from the invariant ") {
            current = rest.split_whitespace().next();
        } else if let Some((_, rest)) = line.split_once("VCGen produced ")
            && let Some(name) = current.take()
            && let Some(Ok(count)) = rest.split_whitespace().next().map(str::parse::<usize>)
        {
            conditions.insert(name, count);
        }
    }
    let mut next = invariants.len();
    for invariant in &invariants {
        let count = conditions.get(invariant).copied().unwrap_or(1);
        for _ in 1..count {
            if next == index {
                return Some(*invariant);
            }
            next += 1;
        }
    }
    None
}

pub(super) fn find_itf_trace(directory: &Path, decoder: &Decoder<'_>) -> Option<DecodedTrace> {
    fn visit(path: &Path, found: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(path) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                visit(&path, found);
            } else if path
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with(".itf.json"))
            {
                found.push(path);
            }
        }
    }
    let mut files = Vec::new();
    visit(directory, &mut files);
    files.sort();
    let path = files
        .iter()
        .find(|path| {
            path.file_name()
                .is_some_and(|name| name == "violation.itf.json")
        })
        .or_else(|| files.first())?;
    let text = fs::read_to_string(path).ok()?;
    parse_itf_trace(&text, decoder).ok()
}

fn parse_itf_trace(text: &str, decoder: &Decoder<'_>) -> Result<DecodedTrace, String> {
    #[cfg(not(feature = "native"))]
    use super::external_json::Value as JsonValue;
    #[cfg(feature = "native")]
    use crate::lsp::json::Value as JsonValue;

    fn value(json: &JsonValue, translation: &EnumTranslation<'_>) -> Result<Value, String> {
        let decoded = match json {
            JsonValue::Bool(value) => Value::Bool(*value),
            JsonValue::Number(value) => Value::Int(value.clone()),
            JsonValue::String(value) => translation.string(value),
            JsonValue::Array(values) => Value::Sequence(
                values
                    .iter()
                    .map(|item| value(item, translation))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            JsonValue::Object(object) => {
                if let Some(JsonValue::String(value)) = object.get("#bigint") {
                    Value::Int(value.clone())
                } else if let Some(JsonValue::Array(values)) = object.get("#set") {
                    Value::Set(
                        values
                            .iter()
                            .map(|item| value(item, translation))
                            .collect::<Result<Vec<_>, _>>()?,
                    )
                } else if let Some(JsonValue::Array(values)) = object.get("#tup") {
                    Value::Sequence(
                        values
                            .iter()
                            .map(|item| value(item, translation))
                            .collect::<Result<Vec<_>, _>>()?,
                    )
                } else if let Some(JsonValue::Array(entries)) = object.get("#map") {
                    let mut map = Vec::new();
                    for entry in entries {
                        let pair = entry
                            .array()
                            .filter(|pair| pair.len() == 2)
                            .ok_or("invalid ITF map entry")?;
                        map.push((value(&pair[0], translation)?, value(&pair[1], translation)?));
                    }
                    Value::Map(map)
                } else {
                    Value::Map(
                        object
                            .iter()
                            .filter(|(name, _)| name.as_str() != "#meta")
                            .map(|(name, item)| {
                                Ok((translation.string(name), value(item, translation)?))
                            })
                            .collect::<Result<Vec<_>, String>>()?,
                    )
                }
            }
            JsonValue::Null => return Err("null is not a Talia trace value".into()),
        };
        Ok(decoded)
    }

    let translation = EnumTranslation {
        enums: &decoder.enum_values,
    };
    let document = JsonValue::parse(text)?;
    let states = document
        .member("states")
        .and_then(JsonValue::array)
        .ok_or("ITF trace has no states array")?;
    let mut previous = BTreeMap::new();
    let mut decoded_states = Vec::new();
    let mut steps = Vec::new();
    for (index, state) in states.iter().enumerate() {
        let object = state.object().ok_or("ITF state is not an object")?;
        let mut values = BTreeMap::new();
        for (generated, item) in object {
            let Some(variable) = decoder.variables.get(generated) else {
                continue;
            };
            let mut decoded = value(item, &translation)?;
            if variable.integer_range_domain
                && let Value::Sequence(items) = decoded
            {
                decoded = Value::Map(
                    items
                        .into_iter()
                        .enumerate()
                        .map(|(index, item)| (Value::Int((index + 1).to_string()), item))
                        .collect(),
                );
            }
            decoded = decoder.typed_value(decoded, variable.ty);
            values.insert(variable.source_name.clone(), decoded);
        }
        let initial = index == 0;
        let changes = state_changes(&previous, &values, initial);
        let action = if initial {
            Action {
                name: "init".into(),
                arguments: vec![],
                source: decoder.init.clone(),
            }
        } else {
            Action {
                name: String::new(),
                arguments: vec![],
                source: None,
            }
        };
        steps.push(Step {
            index,
            initial,
            action,
            branch: None,
            changes,
            mapped: None,
            fits: None,
        });
        previous = values.clone();
        decoded_states.push(values);
    }
    if steps.is_empty() {
        return Err("ITF trace is empty".into());
    }
    Ok(DecodedTrace {
        trace: Trace {
            steps,
            end: None,
            stored: Default::default(),
        },
        states: decoded_states,
    })
}

struct EnumTranslation<'a> {
    enums: &'a BTreeMap<String, String>,
}
impl EnumTranslation<'_> {
    fn string(&self, name: &str) -> Value {
        match self.enums.get(name) {
            Some(value) => Value::Atom(value.clone()),
            None => Value::String(name.into()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_violated_condition_names_its_invariant() {
        let source = "state x: 0..2\ninit { x = 0 }\nstep { next {} }\nspec main {}\n";
        let checked = crate::check::check(crate::parser::parse("m.tal", source).unwrap()).unwrap();
        let mut job = crate::backend::emit(&checked, "Model").unwrap().jobs[0].clone();
        job.config =
            "SPECIFICATION spec_main\nINVARIANTS TaliaTypeOK def_nonneg def_small\n".into();
        let mut output = String::new();
        for (name, count) in [("TaliaTypeOK", 2), ("def_nonneg", 1), ("def_small", 1)] {
            output.push_str(&format!(
                "  > Producing verification conditions from the invariant {name} I@1\n  > VCGen produced {count} verification condition(s) I@1\n"
            ));
        }
        let violated = |index: usize| {
            let output = format!("{output}State 3: state invariant {index} violated. I@1\n");
            apalache_violated_invariant(&output, &job).map(str::to_string)
        };
        assert_eq!(violated(0).as_deref(), Some("TaliaTypeOK"));
        assert_eq!(violated(2).as_deref(), Some("def_small"));
        assert_eq!(violated(3).as_deref(), Some("TaliaTypeOK"));
        assert_eq!(violated(4), None);
    }

    #[test]
    fn itf_enum_aliases_translate_once_at_all_container_depths() {
        let sources = BTreeMap::from([
            ("main.tal".into(), "use Foo as shallow\nuse Foo/E_Foo as deep\nstate scalar: deep.Other\nstate nested: List(List(deep.Other))\nstate members: Set(deep.Other)\nstate mapping: Map(deep.Other, deep.Other)\ninit { scalar = deep.Bar\nnested = [[deep.Bar]]\nmembers = {deep.Bar}\nmapping = {deep.Bar: deep.Bar} }\nstep { next {} }\ninvariant safe { False }\nspec main {}\n".into()),
            ("Foo.tal".into(), "pub type E { Bar }\n".into()),
            ("Foo/E_Foo.tal".into(), "pub type Other { Bar }\n".into()),
        ]);
        let provider = crate::modules::FileMapProvider::new(sources).unwrap();
        let project = crate::modules::load(&provider, "main.tal").unwrap();
        let checked = crate::check::check_with_names(project.declarations, project.names).unwrap();
        let build = crate::backend::emit(&checked, "Model").unwrap();
        let decoder = Decoder::new(&build, &checked);
        let trace = parse_itf_trace(r##"{"states":[{"v_scalar":"Foo__E_Foo__Other_Foo__E_Foo__Bar","v_nested":[["Foo__E_Foo__Other_Foo__E_Foo__Bar"]],"v_members":{"#set":["Foo__E_Foo__Other_Foo__E_Foo__Bar"]},"v_mapping":{"#map":[["Foo__E_Foo__Other_Foo__E_Foo__Bar","Foo__E_Foo__Other_Foo__E_Foo__Bar"]]}}]}"##, &decoder).unwrap();
        let atom = Value::Atom("Foo__E_Foo__Bar".into());
        let values = &trace.states[0];
        assert_eq!(values["scalar"], atom);
        assert_eq!(
            values["nested"],
            Value::List(vec![Value::List(vec![atom.clone()])])
        );
        assert_eq!(values["members"], Value::Set(vec![atom.clone()]));
        assert_eq!(values["mapping"], Value::Map(vec![(atom.clone(), atom)]));
    }
}
