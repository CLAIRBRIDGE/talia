use super::*;

pub(super) fn property_expectation(
    d: &Decl,
    kind: &str,
    spec_declaration: &Decl,
    spec: &str,
    scenario: &str,
) -> Outcome {
    let mut expectation = if kind == "reach" {
        Outcome::Witness
    } else {
        Outcome::Holds
    };
    for annotation in &d.expectations {
        if annotation.targets.is_empty() {
            expectation = annotation.outcome.clone();
        }
    }
    for annotation in &d.expectations {
        if annotation.targets.iter().any(|name| name == spec) {
            expectation = annotation.outcome.clone();
        }
    }
    for annotation in &spec_declaration.expectations {
        if annotation.targets.iter().any(|name| name == &d.name) {
            expectation = annotation.outcome.clone();
        }
    }
    for annotation in &d.expectations {
        if annotation.targets.iter().any(|name| name == scenario) {
            expectation = annotation.outcome.clone();
        }
    }
    expectation
}

impl Planner<'_> {
    pub(super) fn each_checked_name_has_a_job(&self, spec: &Decl, jobs: &[Job]) -> Result<()> {
        let DeclKind::Spec { checks, .. } = &spec.kind else {
            return Ok(());
        };
        let names = &self.model.names;
        let has_job = |name: &str| {
            jobs.iter()
                .any(|job| names.job_owner(&job.property) == name)
        };
        for property in checks.iter().flat_map(|check| &check.properties) {
            if !has_job(&property.name) {
                return Err(property.span.error(format!(
                    "check names {}, which has no job: it is not checked",
                    names.display(&property.name)
                )));
            }
        }
        for expectation in &spec.expectations {
            for (target, span) in expectation.targets.iter().zip(&expectation.target_spans) {
                if names.is_reach_function(target) && !names.indexed_reach_built(target) {
                    return Err(span.error(format!(
                        "expect names {}, which has no job: it is not checked yet",
                        names.display(target)
                    )));
                }
            }
        }
        Ok(())
    }

    pub(super) fn unchecked_reach(&self, d: &Decl) -> crate::ast::Diagnostic {
        let names = &self.model.names;
        let span = match &d.kind {
            DeclKind::Fn(function) => function
                .parameters
                .first()
                .map_or(&d.span, |index| &index.span),
            _ => &d.span,
        };
        let cause = names
            .indexed_reach_cause(&d.name)
            .unwrap_or("its jobs were not built");
        span.error(format!(
            "{} is a reach of an indexed instance, and Talia cannot check it: {cause}; list the other properties in a check line of the spec, or remove the reach",
            names.display(&d.name)
        ))
    }

    pub(super) fn indexed_reach_checks(
        &self,
        d: &Decl,
        scenario: &str,
    ) -> Option<Vec<(String, Option<String>, String)>> {
        let names = &self.model.names;
        let parts = names.indexed_reach_properties(&d.name, scenario)?;
        let operator = |name: &str| Some(format!("not_{}", self.names.get(name)?));
        if parts.is_empty() {
            let carrier = names.indexed_job(&d.name)?;
            return Some(vec![(
                d.name.clone(),
                Some(carrier.to_string()),
                operator(carrier)?,
            )]);
        }
        parts
            .iter()
            .map(|part| Some((part.clone(), None, operator(part)?)))
            .collect()
    }

    pub(super) fn indexed_job_kind(&self, name: &str) -> Option<&str> {
        let job = self.model.names.indexed_job(name)?;
        self.model
            .declarations
            .iter()
            .find(|declaration| declaration.name == job)
            .and_then(|declaration| match &declaration.kind {
                DeclKind::Property(kind, _) => Some(kind.as_str()),
                _ => None,
            })
    }

    pub(super) fn property_operator(
        &self,
        d: &Decl,
        kind: &str,
    ) -> Result<(bool, Option<String>, String)> {
        let indexed = self.model.names.indexed_job(&d.name);
        let step = kind == "invariant"
            && match (&d.kind, indexed) {
                (DeclKind::Property(..), _) => self.step_names.contains(&d.name),
                (_, Some(job)) => self.step_names.contains(job),
                _ => true,
            };
        let frame = self
            .model
            .names
            .mapped_step_frame(&d.name)
            .filter(|_| step)
            .or(indexed)
            .map(str::to_string);
        if step && self.model.names.is_mapped_property(&d.name) && frame.is_none() {
            return Err(d.span.error(format!(
                "internal error: the step invariant {} of a mapped instance has no frame",
                self.model.names.display(&d.name)
            )));
        }
        let operator = if kind == "reach" {
            format!("not_{}", self.names[&d.name])
        } else {
            self.names[frame.as_deref().unwrap_or(&d.name)].clone()
        };
        Ok((step, frame, operator))
    }
}
