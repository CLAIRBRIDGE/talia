use super::*;

impl Planner<'_> {
    pub(super) fn jobs(&self) -> Result<Vec<Job>> {
        let cases = self.cases()?;
        let repeated_scenarios = cases.iter().fold(
            BTreeMap::<String, usize>::new(),
            |mut counts, (scenario, ..)| {
                *counts.entry(scenario.clone()).or_default() += 1;
                counts
            },
        );
        let tlc_symmetric_enums = if self.emit_tlc_symmetry {
            self.model
                .enums
                .keys()
                .map(String::as_str)
                .collect::<BTreeSet<_>>()
        } else {
            self.model
                .symmetries
                .iter()
                .flat_map(|symmetry| symmetry.sets.iter().map(|set| set.enum_name.as_str()))
                .collect::<BTreeSet<_>>()
        };
        let mut jobs = vec![];
        for (scenario, spec, values, span) in cases {
            let job_prefix = if repeated_scenarios[&scenario] > 1 {
                format!("{scenario}__{spec}")
            } else {
                scenario.clone()
            };
            let mut base = format!("SPECIFICATION {}\n", self.names[&spec]);
            let symmetry = self
                .model
                .symmetries
                .iter()
                .find(|symmetry| symmetry.scenario == scenario && symmetry.spec == spec);
            let mut symmetric_enums = tlc_symmetric_enums.clone();
            if !self.emit_tlc_symmetry
                && let Some(symmetry) = symmetry
                && self
                    .model
                    .names
                    .indexed_reach_carriers()
                    .iter()
                    .any(|(function, ..)| {
                        crate::check::indexed_reach_refused(self.model, function, &spec, &scenario)
                            .is_some()
                    })
            {
                for set in &symmetry.sets {
                    symmetric_enums.remove(set.enum_name.as_str());
                }
            }
            if self.emit_tlc_symmetry {
                for value in tlc_model_values(self.model) {
                    base.push_str(&format!("CONSTANT {value} = {value}\n"));
                }
            }
            if !self.model.assertions.is_empty() {
                base.push_str(&format!(
                    "CONSTANT {} = 0\n",
                    crate::artifact::ASSERT_SELECTOR
                ));
            }
            if !self
                .model
                .names
                .mapped_assert_operators(&self.model.declarations)
                .is_empty()
            {
                base.push_str(&format!(
                    "CONSTANT {} = 0\n",
                    crate::artifact::MAPPED_ASSERT_SELECTOR
                ));
            }
            for (n, v) in values {
                if scenario_override(&v)
                    || (!self.emit_tlc_symmetry && apalache_override(&v))
                    || (self.string_overrides && super::holds_string(&v))
                {
                    base.push_str(&format!(
                        "CONSTANT {} <- {}\n",
                        self.names[&n],
                        self.input_name(&scenario, &n)
                    ));
                } else {
                    let literal = self.config_value(&v, &symmetric_enums)?;
                    base.push_str(&format!("CONSTANT {} = {literal}\n", self.names[&n]));
                }
            }
            let spec_declaration = self
                .model
                .declarations
                .iter()
                .find(|declaration| declaration.name == spec)
                .expect("planned spec declaration");
            let (job_constraints, job_view) = match &spec_declaration.kind {
                DeclKind::Spec {
                    constraints, view, ..
                } => (
                    constraints
                        .iter()
                        .map(|clause| clause.target.name.clone())
                        .collect::<Vec<_>>(),
                    view.as_ref().map(|clause| clause.target.name.clone()),
                ),
                _ => unreachable!(),
            };
            if let DeclKind::Spec {
                constraints,
                action_constraints,
                view,
                ..
            } = &spec_declaration.kind
            {
                let generated_spec = &self.names[&spec];
                if !constraints.is_empty() {
                    base.push_str(&format!(
                        "CONSTRAINT {}\n",
                        constraint_operator(generated_spec)
                    ));
                }
                if !action_constraints.is_empty() {
                    base.push_str(&format!(
                        "ACTION_CONSTRAINT {}\n",
                        action_constraint_operator(generated_spec)
                    ));
                }
                if view.is_some() {
                    base.push_str(&format!("VIEW {}\n", view_operator(generated_spec)));
                }
            }
            let checked_properties = match &spec_declaration.kind {
                DeclKind::Spec { checks, .. } if !checks.is_empty() => Some(
                    checks
                        .iter()
                        .flat_map(|check| {
                            check
                                .properties
                                .iter()
                                .map(|property| property.name.as_str())
                        })
                        .collect::<BTreeSet<_>>(),
                ),
                _ => None,
            };
            if spec_declaration
                .allowances
                .iter()
                .any(|allowance| allowance.value == "Deadlock")
            {
                base.push_str("CHECK_DEADLOCK FALSE\n");
            }
            let symmetry_for = |safety: bool| {
                symmetry.map(|symmetry| {
                    let active = symmetry.sets.iter().any(|set| set.constructors.len() >= 2);
                    JobSymmetry {
                        group_size: symmetry.group_size,
                        sets: symmetry.sets.clone(),
                        applied: safety && self.emit_tlc_symmetry,
                        operator: (self.emit_tlc_symmetry && safety && active)
                            .then(|| format!("TaliaSymmetry_{job_prefix}")),
                        not_applied: if !safety {
                            Some("not applied: temporal property".into())
                        } else if !self.emit_tlc_symmetry {
                            Some("not applied: engine".into())
                        } else {
                            None
                        },
                    }
                })
            };
            let config_with_symmetry = |mut config: String, symmetry: &Option<JobSymmetry>| {
                if let Some(operator) = symmetry
                    .as_ref()
                    .and_then(|symmetry| symmetry.operator.as_ref())
                {
                    config.push_str(&format!("SYMMETRY {operator}\n"));
                }
                config
            };
            let structural_symmetry = symmetry_for(true);
            let structural_job = jobs.len();
            jobs.push(Job {
                name: format!("{job_prefix}__types"),
                scenario: scenario.clone(),
                spec: spec.clone(),
                property: "<structural>".into(),
                kind: "structural".into(),
                step: false,
                expected: Outcome::Holds,
                checked_operator: "TaliaTypeOK".into(),
                config: config_with_symmetry(
                    format!("{base}INVARIANT TaliaTypeOK\n"),
                    &structural_symmetry,
                ),
                span,
                names: self.model.names.clone(),
                symmetry: structural_symmetry,
                refinement: None,
                constraints: job_constraints.clone(),
                view: job_view.clone(),
                frame: None,
            });
            let DeclKind::Spec { refinements, .. } = &spec_declaration.kind else {
                unreachable!()
            };
            for refinement in refinements {
                let init = refinement
                    .init
                    .clone()
                    .expect("module loader resolves refinement init");
                let step_operator = refinement
                    .step
                    .clone()
                    .expect("module loader resolves refinement step");
                let abstract_spec = refinement
                    .abstract_spec
                    .clone()
                    .expect("module loader resolves abstract spec");
                let instance = refinement
                    .instance
                    .clone()
                    .expect("module loader resolves refinement instance");
                let job_symmetry = symmetry_for(true);
                let refinement_name = format!(
                    "{job_prefix}__{}",
                    refinement.target.name.replace('.', "__")
                );
                let tlc_spec = format!("spec_{abstract_spec}");
                let tlc_operator = format!("TaliaRefinementSafety_{refinement_name}");
                let tlc_properties = tlc_operator.clone();
                let config = config_with_symmetry(
                    format!("{base}INVARIANT TaliaTypeOK\nPROPERTIES {tlc_properties}\n"),
                    &job_symmetry,
                );
                jobs.push(Job {
                    name: refinement_name,
                    scenario: scenario.clone(),
                    spec: spec.clone(),
                    property: refinement.target.name.clone(),
                    kind: "refinement".into(),
                    step: true,
                    expected: Outcome::Holds,
                    checked_operator: self.names[&step_operator].clone(),
                    config,
                    span: refinement.span.clone(),
                    names: self.model.names.clone(),
                    symmetry: job_symmetry,
                    refinement: Some(JobRefinement {
                        instance: instance.clone(),
                        init: init.clone(),
                        step: step_operator,
                        abstract_spec: abstract_spec.clone(),
                        tlc_spec: tlc_spec.clone(),
                        index_domain: refinement.index_domain.clone(),
                        fairness: vec![],
                    }),
                    constraints: job_constraints.clone(),
                    view: job_view.clone(),
                    frame: None,
                });
                let fairness = refinement
                    .fairness
                    .iter()
                    .map(|fairness| JobRefinementFairness {
                        strong: fairness.strong,
                        action: fairness.action.clone(),
                        guard: fairness.guard.clone(),
                        arguments: fairness.arguments.clone(),
                        values: fairness.values.clone(),
                        index_domain: fairness.index_domain.clone(),
                        source: fairness.span.clone(),
                    })
                    .collect::<Vec<_>>();
                if !fairness.is_empty() {
                    let fairness_symmetry = symmetry_for(false);
                    let fairness_name = format!(
                        "{job_prefix}__{}__fairness",
                        refinement.target.name.replace('.', "__")
                    );
                    let fairness_operator = format!("TaliaRefinementFairness_{fairness_name}");
                    let fairness_properties = fairness_operator.clone();
                    jobs.push(Job {
                        name: fairness_name,
                        scenario: scenario.clone(),
                        spec: spec.clone(),
                        property: format!("{}.fairness", refinement.target.name),
                        kind: "refinement_fairness".into(),
                        step: false,
                        expected: Outcome::Holds,
                        checked_operator: fairness_operator.clone(),
                        config: format!(
                            "{base}INVARIANT TaliaTypeOK\nPROPERTIES {fairness_properties}\n"
                        ),
                        span: refinement.span.clone(),
                        names: self.model.names.clone(),
                        symmetry: fairness_symmetry,
                        refinement: Some(JobRefinement {
                            instance: instance.clone(),
                            init,
                            step: refinement.step.clone().unwrap(),
                            abstract_spec,
                            tlc_spec,
                            index_domain: refinement.index_domain.clone(),
                            fairness,
                        }),
                        constraints: job_constraints.clone(),
                        view: job_view.clone(),
                        frame: None,
                    });
                }
            }
            for d in &self.model.declarations {
                let kind = match &d.kind {
                    DeclKind::Property(kind, _) => kind.as_str(),
                    DeclKind::Fn(_) if self.model.names.mapped_step_frame(&d.name).is_some() => {
                        "invariant"
                    }
                    DeclKind::Fn(_) => match self.indexed_job_kind(&d.name) {
                        Some(kind) => kind,
                        None => continue,
                    },
                    _ => continue,
                };
                if self.model.names.is_hidden_property(&d.name) {
                    continue;
                }
                let named = checked_properties
                    .as_ref()
                    .is_some_and(|properties| properties.contains(d.name.as_str()));
                if self.model.names.is_mapped_property(&d.name)
                    && !named
                    && !spec_declaration
                        .expectations
                        .iter()
                        .any(|expectation| expectation.targets.iter().any(|name| name == &d.name))
                {
                    continue;
                }
                if checked_properties.is_some() && !named {
                    continue;
                }
                let expectation = property_expectation(d, kind, spec_declaration, &spec, &scenario);
                let mut unreduced = None;
                let (step, checks) = if kind == "reach" && matches!(d.kind, DeclKind::Fn(_)) {
                    unreduced =
                        crate::check::indexed_reach_refused(self.model, &d.name, &spec, &scenario);
                    match self.indexed_reach_checks(d, &scenario) {
                        Some(checks) => (false, checks),
                        None => return Err(self.unchecked_reach(d)),
                    }
                } else {
                    let (step, frame, operator) = self.property_operator(d, kind)?;
                    (step, vec![(d.name.clone(), frame, operator)])
                };
                for (property, frame, operator) in checks {
                    let job_symmetry = match &unreduced {
                        Some(cause) => symmetry_for(false).map(|mut symmetry| {
                            symmetry.not_applied = Some(format!("not applied: {cause}"));
                            symmetry
                        }),
                        None => symmetry_for(kind != "temporal"),
                    };
                    let checked = frame.as_deref().unwrap_or(property.as_str());
                    let mapped_assert = self
                        .model
                        .names
                        .mapped_assert_operators(&self.model.declarations)
                        .iter()
                        .position(|operator| operator == checked);
                    let (config, operator) = if let Some(position) = mapped_assert {
                        let selector = crate::artifact::MAPPED_ASSERT_SELECTOR;
                        let selected = base.replace(
                            &format!("CONSTANT {selector} = 0"),
                            &format!("CONSTANT {selector} = {}", position + 1),
                        );
                        let flag = crate::artifact::mapped_assert_invariant(position);
                        (format!("{selected}INVARIANTS TaliaTypeOK {flag}\n"), flag)
                    } else if kind == "temporal" || step {
                        (
                            format!("{base}INVARIANT TaliaTypeOK\nPROPERTY {operator}\n"),
                            operator,
                        )
                    } else {
                        (
                            format!("{base}INVARIANTS TaliaTypeOK {operator}\n"),
                            operator,
                        )
                    };
                    let config = config_with_symmetry(config, &job_symmetry);
                    jobs.push(Job {
                        name: format!("{job_prefix}__{property}"),
                        scenario: scenario.clone(),
                        spec: spec.clone(),
                        property,
                        kind: kind.to_string(),
                        step,
                        expected: expectation.clone(),
                        checked_operator: operator,
                        config,
                        span: d.span.clone(),
                        names: self.model.names.clone(),
                        symmetry: job_symmetry,
                        refinement: None,
                        constraints: job_constraints.clone(),
                        view: job_view.clone(),
                        frame,
                    });
                }
            }
            for (index, assertion) in self.model.assertions.iter().enumerate() {
                if checked_properties
                    .as_ref()
                    .is_some_and(|properties| !properties.contains(assertion.name.as_str()))
                {
                    continue;
                }
                let mut expectation = Outcome::Holds;
                for annotation in &spec_declaration.expectations {
                    if annotation
                        .targets
                        .iter()
                        .any(|name| name == &assertion.name)
                    {
                        expectation = annotation.outcome.clone();
                    }
                }
                let operator = crate::artifact::assert_invariant(index);
                let assertion_base = base.replace(
                    &format!("CONSTANT {} = 0", crate::artifact::ASSERT_SELECTOR),
                    &format!(
                        "CONSTANT {} = {}",
                        crate::artifact::ASSERT_SELECTOR,
                        index + 1
                    ),
                );
                let job_symmetry = symmetry_for(true);
                let config = config_with_symmetry(
                    format!("{assertion_base}INVARIANTS TaliaTypeOK {operator}\n"),
                    &job_symmetry,
                );
                jobs.push(Job {
                    name: format!("{job_prefix}__{}", assertion.name),
                    scenario: scenario.clone(),
                    spec: spec.clone(),
                    property: assertion.name.clone(),
                    kind: "assert".into(),
                    step: true,
                    expected: expectation,
                    checked_operator: operator,
                    config,
                    span: assertion.span.clone(),
                    names: self.model.names.clone(),
                    symmetry: job_symmetry,
                    refinement: None,
                    constraints: job_constraints.clone(),
                    view: job_view.clone(),
                    frame: None,
                });
            }
            self.each_checked_name_has_a_job(spec_declaration, &jobs[structural_job..])?;
            if jobs[structural_job + 1..]
                .iter()
                .any(|job| job.expected == Outcome::Deadlock)
            {
                jobs[structural_job].expected = Outcome::Deadlock;
            }
        }
        let mut names = BTreeSet::new();
        for job in &jobs {
            if !names.insert(job.name.to_ascii_lowercase()) {
                return Err(job.span.error("generated case/property filename collision (including case-insensitive file systems)"));
            }
        }
        if jobs.is_empty() {
            return Err(self.model.declarations[0].span.error(
                "no configured spec runs; declare a spec and scenarios for its required parameters",
            ));
        }
        Ok(jobs)
    }
}
