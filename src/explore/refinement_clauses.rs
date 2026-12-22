use super::*;

#[derive(Debug, Serialize)]
pub struct Clause {
    pub spec: String,
    pub instance: String,
    pub reference: String,
    pub indexed: bool,
    pub maps: Vec<ClauseMap>,
    pub job: String,
}

#[derive(Debug, Serialize)]
pub struct ClauseMap {
    pub state: String,
    pub source: crate::ast::Span,
}

pub fn refinement_indexed(checked: &Checked, job: &Job) -> bool {
    let Some(refinement) = &job.refinement else {
        return false;
    };
    refinement.index_domain.is_some()
        || checked
            .names
            .mapped_instances()
            .find(|(name, _)| *name == refinement.instance)
            .is_none_or(|(_, instance)| instance.indexed.iter().any(|indexed| *indexed))
}

pub fn refinement_clauses(model: &core::Model, checked: &Checked, jobs: &[Job]) -> Vec<Clause> {
    let arena = ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    let names = &checked.names;
    let mut seen = HashSet::default();
    let mut clauses = Vec::new();
    for job in jobs {
        let Some(refinement) = &job.refinement else {
            continue;
        };
        if job.kind != "refinement" || !seen.insert((job.spec.clone(), refinement.instance.clone()))
        {
            continue;
        }
        let maps = names
            .mapped_instances()
            .find(|(name, _)| *name == refinement.instance)
            .map(|(_, instance)| {
                instance
                    .states
                    .iter()
                    .filter_map(|(authored, _, generated)| {
                        let symbol = explorer.generated_symbols.get(generated.as_str())?;
                        let Some(DefinitionKind::Value(expression)) =
                            explorer.definitions[symbol.0]
                        else {
                            return None;
                        };
                        Some(ClauseMap {
                            state: authored.clone(),
                            source: model.expressions[expression.0].origin.clone(),
                        })
                    })
                    .collect()
            })
            .unwrap_or_default();
        clauses.push(Clause {
            spec: names.display(&job.spec).to_owned(),
            instance: names.display(&refinement.instance).to_owned(),
            reference: job_label(job),
            indexed: refinement_indexed(checked, job),
            maps,
            job: job_label(job),
        });
    }
    clauses
}
