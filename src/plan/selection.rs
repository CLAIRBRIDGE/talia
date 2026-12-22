use super::*;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SelectionRequest {
    pub scenario: Vec<String>,
    pub property: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelectionSummary {
    pub scenario: Vec<String>,
    pub property: Vec<String>,
    pub selected: usize,
    pub total: usize,
}

pub struct SelectedJobs {
    pub selected: Vec<Job>,
    pub unselected: Vec<Job>,
    pub summary: SelectionSummary,
}

pub fn select_jobs(
    model: &Checked,
    jobs: &[Job],
    request: &SelectionRequest,
) -> std::result::Result<SelectedJobs, String> {
    select_owned_jobs(model, jobs.to_vec(), request)
}

pub fn select_owned_jobs(
    model: &Checked,
    jobs: Vec<Job>,
    request: &SelectionRequest,
) -> std::result::Result<SelectedJobs, String> {
    let total = jobs.len();
    let scenarios = model
        .declarations
        .iter()
        .filter(|declaration| {
            matches!(
                declaration.kind,
                DeclKind::Spec { .. } | DeclKind::Scenario { .. }
            )
        })
        .map(|declaration| declaration.name.clone())
        .collect::<BTreeSet<_>>();
    let mut properties = model
        .declarations
        .iter()
        .filter(|declaration| match declaration.kind {
            DeclKind::Property(..) => !model.names.is_hidden_property(&declaration.name),
            DeclKind::Fn(_) => {
                model.names.indexed_job(&declaration.name).is_some()
                    || model.names.mapped_step_frame(&declaration.name).is_some()
            }
            _ => false,
        })
        .map(|declaration| declaration.name.clone())
        .collect::<BTreeSet<_>>();
    let owner = |job: &Job| model.names.job_owner(&job.property).to_string();
    properties.extend(jobs.iter().map(owner));
    properties.extend(
        model
            .assertions
            .iter()
            .map(|assertion| assertion.name.clone()),
    );
    properties.insert("<structural>".into());
    let scenario_names = resolve_names(
        "scenario",
        &request.scenario,
        &scenarios,
        &model.names,
        &BTreeMap::new(),
    )?;
    let indexed = indexed_forms(&properties, &model.names);
    let (parts, asked) = reach_parts(model, &jobs, &request.property, &indexed)?;
    let property_names = resolve_names("property", &asked, &properties, &model.names, &indexed)?;

    let scenario_filter = scenario_names.iter().collect::<BTreeSet<_>>();
    let property_filter = property_names.iter().collect::<BTreeSet<_>>();
    let mut selected = Vec::new();
    let mut unselected = Vec::new();
    for job in jobs {
        let scenario_matches =
            scenario_filter.is_empty() || scenario_filter.contains(&job.scenario);
        let property_matches = (property_filter.is_empty() && parts.is_empty())
            || property_filter.contains(&owner(&job))
            || parts.contains(&job.property);
        if scenario_matches && property_matches {
            selected.push(job);
        } else {
            unselected.push(job);
        }
    }
    if selected.is_empty() {
        return Err(format!(
            "selection matched zero jobs; valid scenarios: {}; valid properties: {}",
            listed(&shown_names(&scenarios, &model.names)),
            listed(&shown_names(&properties, &model.names))
        ));
    }
    for (asked, name) in asked.iter().zip(&property_names) {
        if selected.iter().any(|job| &owner(job) == name) {
            continue;
        }
        let in_other_scenario = unselected.iter().any(|job| &owner(job) == name);
        let reason = if in_other_scenario {
            "its jobs are in another scenario than the selected ones"
        } else {
            "no spec of the selection checks it"
        };
        let checked = selected
            .iter()
            .chain(unselected.iter().filter(|job| {
                scenario_filter.is_empty() || scenario_filter.contains(&job.scenario)
            }))
            .map(owner)
            .collect::<BTreeSet<_>>();
        return Err(format!(
            "property {asked:?} has no job to run: {reason}; properties with a job: {}",
            listed(&shown_names(&checked, &model.names))
        ));
    }
    Ok(SelectedJobs {
        summary: SelectionSummary {
            scenario: unique(&request.scenario),
            property: unique(&request.property),
            selected: selected.len(),
            total,
        },
        selected,
        unselected,
    })
}

const INDEX_MARK: &str = "\u{0}";

fn indexed_forms(
    valid: &BTreeSet<String>,
    names: &crate::modules::NameTable,
) -> BTreeMap<String, Vec<String>> {
    valid
        .iter()
        .filter_map(|name| {
            let levels = names.indexed_job_levels(name);
            (levels > 0).then(|| {
                let label = names.indexed_job_label(name, &vec![INDEX_MARK.to_string(); levels]);
                let mark = format!("[{INDEX_MARK}]");
                (
                    name.clone(),
                    label.split(&mark).map(str::to_string).collect(),
                )
            })
        })
        .collect()
}

fn reach_parts(
    model: &Checked,
    jobs: &[Job],
    requested: &[String],
    indexed: &BTreeMap<String, Vec<String>>,
) -> std::result::Result<(BTreeSet<String>, Vec<String>), String> {
    let names = &model.names;
    let mut parts = BTreeSet::new();
    let mut others = Vec::new();
    for asked in requested {
        let label = |job: &&Job| names.indexed_reach_label(&job.property);
        let matching = jobs
            .iter()
            .filter(|job| label(job) == Some(asked.as_str()))
            .map(|job| job.property.clone())
            .collect::<Vec<_>>();
        if !matching.is_empty() {
            parts.extend(matching);
            continue;
        }
        let reach = indexed
            .iter()
            .find(|(job, cut)| names.is_reach_function(job) && fits_indexed(asked, cut));
        if let Some((function, _)) = reach {
            let valid = jobs
                .iter()
                .filter(|job| names.indexed_reach_parent(&job.property) == Some(function))
                .filter_map(|job| label(&job).map(str::to_string))
                .collect::<BTreeSet<_>>();
            return Err(format!(
                "property {asked:?} names no index of {}; its indexes: {}",
                names.display(function),
                listed(&valid)
            ));
        }
        others.push(asked.clone());
    }
    Ok((parts, others))
}

fn fits_indexed(requested: &str, parts: &[String]) -> bool {
    let Some((first, others)) = parts.split_first() else {
        return false;
    };
    let Some(mut rest) = requested.strip_prefix(first.as_str()) else {
        return false;
    };
    for part in others {
        let Some(inner) = rest.strip_prefix('[') else {
            return false;
        };
        let mut depth = 1;
        let end = inner.char_indices().find_map(|(at, character)| {
            match character {
                '[' => depth += 1,
                ']' => depth -= 1,
                _ => {}
            }
            (depth == 0).then_some(at)
        });
        let Some(after) = end
            .filter(|&end| end > 0)
            .and_then(|end| inner[end + 1..].strip_prefix(part.as_str()))
        else {
            return false;
        };
        rest = after;
    }
    rest.is_empty()
}

fn resolve_names(
    kind: &str,
    requested: &[String],
    valid: &BTreeSet<String>,
    names: &crate::modules::NameTable,
    indexed: &BTreeMap<String, Vec<String>>,
) -> std::result::Result<Vec<String>, String> {
    if requested.is_empty() {
        return Ok(Vec::new());
    }
    let mut choices = std::collections::HashMap::<&str, usize>::new();
    let mut index = std::collections::HashMap::<&str, Vec<&String>>::new();
    for name in valid {
        let short = names.short(name);
        let qualified = names.qualified(name);
        *choices.entry(short).or_default() += 1;
        index.entry(short).or_default().push(name);
        if short != qualified {
            index.entry(qualified).or_default().push(name);
        }
    }
    let accepted = shown_names(valid, names);
    let mut listing = accepted.clone();
    listing.extend(indexed.values().map(|parts| parts.join("[<index>]")));
    requested
        .iter()
        .map(|name| {
            let matches = index.get(name.as_str()).map(Vec::as_slice).unwrap_or(&[]);
            let with_index = || {
                indexed
                    .iter()
                    .filter(|(_, parts)| fits_indexed(name, parts))
                    .map(|(job, _)| job)
                    .collect::<Vec<_>>()
            };
            match matches {
                [only] => Ok((*only).clone()),
                [] => {
                    if let [only] = with_index().as_slice() {
                        return Ok((*only).clone());
                    }
                    validate_names(kind, std::slice::from_ref(name), &accepted, &listing)?;
                    unreachable!("unknown name validation returns an error")
                }
                _ => Err(format!(
                    "ambiguous {kind} {name:?}; use one of: {}",
                    matches
                        .iter()
                        .map(|value| names.qualified(value))
                        .collect::<Vec<_>>()
                        .join(", ")
                )),
            }
        })
        .collect()
}

fn shown_names(valid: &BTreeSet<String>, names: &crate::modules::NameTable) -> BTreeSet<String> {
    let mut choices = std::collections::HashMap::<&str, usize>::new();
    for name in valid {
        *choices.entry(names.short(name)).or_default() += 1;
    }
    valid
        .iter()
        .map(|name| {
            let short = names.short(name);
            if choices[short] == 1 {
                short.to_string()
            } else {
                names.qualified(name).to_string()
            }
        })
        .collect()
}

fn validate_names(
    kind: &str,
    requested: &[String],
    valid: &BTreeSet<String>,
    listing: &BTreeSet<String>,
) -> std::result::Result<(), String> {
    for name in requested {
        if valid.contains(name) {
            continue;
        }
        let suggestion = valid
            .iter()
            .map(|candidate| (edit_distance(name, candidate), candidate))
            .min_by_key(|(distance, candidate)| (*distance, candidate.as_str()))
            .filter(|(distance, _)| *distance <= suggestion_limit(name));
        let hint = suggestion
            .map(|(_, candidate)| format!(" Did you mean {candidate:?}?"))
            .unwrap_or_default();
        return Err(format!(
            "unknown {kind} {name:?}.{hint} Valid {kind} names: {}",
            listed(listing)
        ));
    }
    Ok(())
}

fn unique(values: &[String]) -> Vec<String> {
    let mut seen = BTreeSet::new();
    values
        .iter()
        .filter(|value| seen.insert((*value).clone()))
        .cloned()
        .collect()
}

fn listed(values: &BTreeSet<String>) -> String {
    values.iter().cloned().collect::<Vec<_>>().join(", ")
}

fn suggestion_limit(value: &str) -> usize {
    2.max(value.chars().count() / 3)
}

fn edit_distance(left: &str, right: &str) -> usize {
    let right = right.chars().collect::<Vec<_>>();
    let mut previous = (0..=right.len()).collect::<Vec<_>>();
    for (left_index, left_character) in left.chars().enumerate() {
        let mut current = vec![left_index + 1];
        for (right_index, right_character) in right.iter().enumerate() {
            current.push(
                (current[right_index] + 1)
                    .min(previous[right_index + 1] + 1)
                    .min(previous[right_index] + usize::from(left_character != *right_character)),
            );
        }
        previous = current;
    }
    previous[right.len()]
}

#[cfg(test)]
mod cost_tests {
    use super::*;
    #[test]
    fn cost_names_scale_and_keep_ambiguity_order() {
        let mut names = crate::modules::NameTable::default();
        let valid = (0..20_000)
            .map(|i| {
                let name = format!("p{i:05}");
                names.insert_core(&name, &name, format!("m.{name}"));
                name
            })
            .collect::<BTreeSet<_>>();
        let requested = valid.iter().cloned().collect::<Vec<_>>();
        assert_eq!(
            resolve_names("property", &requested, &valid, &names, &BTreeMap::new()).unwrap(),
            requested
        );
        let snapshot = names.clone();
        names.insert_core("a", "shared", "left.shared");
        names.insert_core("b", "shared", "right.shared");
        assert_eq!(snapshot.display("a"), "a");
        assert_eq!(names.display("a"), "left.shared");
        assert_eq!(
            resolve_names(
                "property",
                &["shared".into()],
                &BTreeSet::from(["b".into(), "a".into()]),
                &names,
                &BTreeMap::new()
            )
            .unwrap_err(),
            "ambiguous property \"shared\"; use one of: left.shared, right.shared"
        );
        for name in &requested {
            assert_eq!(snapshot.display(name), name);
        }
    }
}
