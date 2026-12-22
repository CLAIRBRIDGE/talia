use super::*;

impl Checker<'_> {
    pub(super) fn scenario_value(&self, value: &Expr) -> Result<()> {
        match &value.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::String(_) => Ok(()),
            ExprKind::Tuple(values) => {
                for value in values {
                    self.scenario_value(value)?;
                }
                Ok(())
            }
            ExprKind::Name(name) if self.model.constructors.contains_key(name) => Ok(()),
            ExprKind::Name(name)
                if self
                    .indices
                    .get(name)
                    .is_some_and(|index| matches!(self.declarations[*index].kind, DeclKind::Const(..))) =>
            {
                let index = self.indices[name];
                let DeclKind::Const(constant, _) = &self.declarations[index].kind else {
                    unreachable!()
                };
                let rendered = match &constant.kind {
                    ExprKind::Int(value) => value.clone(),
                    ExprKind::Bool(value) => if *value { "True".into() } else { "False".into() },
                    ExprKind::String(value) => format!("\"{value}\""),
                    _ => "a non-literal value".into(),
                };
                Err(value.span.error(format!(
                    "scenario values must be literals; {name} is a constant (value {rendered})"
                )))
            }
            ExprKind::Name(name) => {
                Err(value.span.error(format!("unknown enum constructor {name}")))
            }
            ExprKind::Unary(operator, inner)
                if operator == "-" && matches!(inner.kind, ExprKind::Int(_)) =>
            {
                Ok(())
            }
            ExprKind::Call(callee, values)
                if call_name(callee).as_deref() == Some("set.empty") && values.is_empty() =>
            {
                Ok(())
            }
            ExprKind::Call(callee, values) if call_name(callee).as_deref() == Some("set.of") => {
                for element in values {
                    self.scenario_value(element)?;
                }
                Ok(())
            }
            ExprKind::Call(callee, values)
                if matches!(call_name(callee).as_deref(), Some("list.empty" | "list.of")) =>
            {
                for value in values {
                    self.scenario_value(value)?;
                }
                Ok(())
            }
            ExprKind::Record { copy: None, fields, .. } => {
                for (_, value, _) in fields {
                    self.scenario_value(value)?;
                }
                Ok(())
            }
            ExprKind::Record { copy: Some(_), .. } => Err(value
                .span
                .error("scenario records must be trivial literals and cannot use copy-update")),
            ExprKind::MapLiteral {
                spread: None,
                entries,
            } => {
                for (key, value) in entries {
                    self.scenario_value(key)?;
                    self.scenario_value(value)?;
                }
                Ok(())
            }
            ExprKind::MapLiteral { spread: Some(_), .. } => Err(value
                .span
                .error("scenario maps must be literals and cannot use spread-update")),
            _ => Err(value
                .span
                .error("scenario values must be literals: integer, Boolean, string, enum, tuple, set, list, map, or record")),
        }
    }

    pub(super) fn annotations(&self, declarations: &[Decl]) -> Result<()> {
        for d in declarations {
            for allowance in &d.allowances {
                if !matches!(d.kind, DeclKind::Spec { .. }) {
                    return Err(allowance.span.error("@allow attaches only to a spec"));
                }
                if !matches!(allowance.value.as_str(), "Deadlock" | "Stuttering") {
                    return Err(allowance
                        .span
                        .error(format!("unknown allow value {}", allowance.value)));
                }
            }
            let mut seen = BTreeSet::new();
            for allowance in &d.allowances {
                if !seen.insert(&allowance.value) {
                    return Err(allowance
                        .span
                        .error(format!("duplicate allow {}", allowance.value)));
                }
            }
            self.expectations(d)?;
        }
        for spec in declarations
            .iter()
            .filter(|d| matches!(d.kind, DeclKind::Spec { .. }))
        {
            let mut checked_properties = None;
            if let DeclKind::Spec { runs, checks, .. } = &spec.kind {
                let scenarios = declarations
                    .iter()
                    .filter(|declaration| matches!(declaration.kind, DeclKind::Scenario { .. }))
                    .map(|declaration| declaration.name.as_str())
                    .collect::<BTreeSet<_>>();
                for run in runs {
                    if run.scenarios.is_empty() {
                        return Err(run.span.error("run must name at least one scenario"));
                    }
                    for scenario in &run.scenarios {
                        if !scenarios.contains(scenario.name.as_str()) {
                            return Err(scenario.span.error(unknown_name(
                                "scenario",
                                &scenario.name,
                                &scenarios,
                            )));
                        }
                    }
                }
                let properties = declarations
                    .iter()
                    .filter(|declaration| self.is_property(declaration))
                    .map(|declaration| declaration.name.as_str())
                    .chain(
                        self.model
                            .assertions
                            .iter()
                            .map(|assertion| assertion.name.as_str()),
                    )
                    .collect::<BTreeSet<_>>();
                let mut selected = BTreeSet::new();
                for check in checks {
                    for property in &check.properties {
                        if !properties.contains(property.name.as_str()) {
                            return Err(property.span.error(unknown_name(
                                "property",
                                &property.name,
                                &properties,
                            )));
                        }
                        if !selected.insert(property.name.as_str()) {
                            return Err(property
                                .span
                                .error(format!("duplicate checked property {}", property.name)));
                        }
                    }
                }
                if !checks.is_empty() {
                    checked_properties = Some(selected);
                }
            }
            let mut seen = BTreeMap::new();
            for expectation in &spec.expectations {
                for (target_index, property) in expectation.targets.iter().enumerate() {
                    let target_span = expectation
                        .target_spans
                        .get(target_index)
                        .unwrap_or(&expectation.span);
                    let assertion = self
                        .model
                        .assertions
                        .iter()
                        .any(|assertion| assertion.name == *property);
                    let index = self.indices.get(property).copied();
                    if index.is_none() && !assertion {
                        let properties = declarations
                            .iter()
                            .filter(|declaration| self.is_property(declaration))
                            .map(|declaration| declaration.name.as_str())
                            .chain(
                                self.model
                                    .assertions
                                    .iter()
                                    .map(|assertion| assertion.name.as_str()),
                            )
                            .collect::<BTreeSet<_>>();
                        return Err(expectation.span.error(unknown_name(
                            "property",
                            property,
                            &properties,
                        )));
                    }
                    if checked_properties
                        .as_ref()
                        .is_some_and(|properties| !properties.contains(property.as_str()))
                    {
                        let property = self.model.names.short(property);
                        let spec = self.model.names.short(&spec.name);
                        return Err(target_span.error(format!(
                            "expect for {property} has no effect: spec {spec} does not check {property}"
                        )));
                    }
                    let kind = if assertion {
                        "assert"
                    } else if let Some(index) = index
                        && let DeclKind::Property(kind, _) = &declarations[index].kind
                    {
                        kind
                    } else if let Some(kind) = self.indexed_job_kind(property) {
                        kind
                    } else if let Some(index) = index
                        && self.is_property(&declarations[index])
                    {
                        "invariant"
                    } else {
                        return Err(expectation
                            .span
                            .error(format!("unknown property {property}")));
                    };
                    self.valid_outcome(kind, &expectation.outcome, &expectation.span)?;
                    if let Some(previous) = seen.insert(property, &expectation.outcome) {
                        return Err(expectation.span.error(if previous != &expectation.outcome {
                            format!("conflicting expectations for {property} in {}", spec.name)
                        } else {
                            "duplicate spec expectation property".into()
                        }));
                    }
                    if let Some(index) = index {
                        for property_expectation in &declarations[index].expectations {
                            if property_expectation
                                .targets
                                .iter()
                                .any(|target| target == &spec.name)
                                && property_expectation.outcome != expectation.outcome
                            {
                                return Err(expectation.span.error(format!(
                                    "conflicting expectations for {property} in {}",
                                    spec.name
                                )));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn is_property(&self, declaration: &Decl) -> bool {
        matches!(declaration.kind, DeclKind::Property(..))
            && !self.model.names.is_hidden_property(&declaration.name)
            || self
                .model
                .names
                .mapped_step_frame(&declaration.name)
                .is_some()
            || self.indexed_job_kind(&declaration.name).is_some()
    }

    fn indexed_job_kind(&self, name: &str) -> Option<&'static str> {
        let job = self.model.names.indexed_job(name)?;
        let index = *self.indices.get(job)?;
        match &self.declarations[index].kind {
            DeclKind::Property(kind, _) => ["invariant", "temporal", "reach"]
                .into_iter()
                .find(|known| known == kind),
            _ => None,
        }
    }

    pub(super) fn valid_outcome(&self, kind: &str, outcome: &Outcome, span: &Span) -> Result<()> {
        let valid = if kind == "reach" {
            matches!(outcome, Outcome::Witness | Outcome::Unreachable)
        } else {
            matches!(
                outcome,
                Outcome::Holds | Outcome::Counterexample | Outcome::Deadlock
            )
        };
        if valid {
            Ok(())
        } else {
            Err(span.error("expectation is incompatible with the property kind"))
        }
    }

    pub(super) fn expectations(&self, d: &Decl) -> Result<()> {
        let mut seen = BTreeSet::new();
        for e in &d.expectations {
            if let DeclKind::Spec { .. } = &d.kind {
                if !e.properties || e.targets.is_empty() {
                    return Err(e
                        .span
                        .error("a spec expectation must name a property with for"));
                }
                continue;
            }
            let kind = if let DeclKind::Property(k, _) = &d.kind {
                k
            } else {
                return Err(e.span.error("@expect attaches only to a property or spec"));
            };
            if e.properties {
                return Err(e.span.error("for expectations attach only to a spec"));
            }
            self.valid_outcome(kind, &e.outcome, &e.span)?;
            let targets = if e.targets.is_empty() {
                vec![String::new()]
            } else {
                e.targets.clone()
            };
            for target in targets {
                if !seen.insert(target.clone()) {
                    return Err(e.span.error("duplicate expectation target"));
                }
                if !target.is_empty()
                    && !self.indices.get(&target).is_some_and(|i| {
                        matches!(
                            self.declarations[*i].kind,
                            DeclKind::Spec { .. } | DeclKind::Scenario { .. }
                        )
                    })
                {
                    return Err(e
                        .span
                        .error(format!("unknown spec/scenario target {target}")));
                }
            }
        }
        Ok(())
    }

    pub(super) fn fairness(&mut self, target: &Expr) -> Result<()> {
        let (name, arguments) = match &target.kind {
            ExprKind::Name(name) => (name.clone(), None),
            ExprKind::Call(callee, arguments) => {
                let Some(name) = call_name(callee) else {
                    return Err(target.span.error("fairness expects a named action"));
                };
                (name, Some(arguments.as_slice()))
            }
            _ => {
                return Err(target.span.error("fairness expects a named action"));
            }
        };
        let Some(index) = self.indices.get(&name).copied() else {
            return Err(target.span.error(format!("unknown name {name}")));
        };
        if matches!(self.declarations[index].kind, DeclKind::Update(..)) {
            return Err(target
                .span
                .error(format!("update {name} cannot be used in a fair clause")));
        }
        if !matches!(
            self.declarations[index].kind,
            DeclKind::Action(..) | DeclKind::Branch(..)
        ) {
            return Err(target.span.error(format!("{name} is not an action")));
        }
        let Type::Function(parameters, _) = self.model.types.get(self.model.globals[&name]).clone()
        else {
            unreachable!()
        };
        let Some(arguments) = arguments else {
            if matches!(self.declarations[index].kind, DeclKind::Branch(..))
                && !parameters.is_empty()
            {
                return Err(target.span.error(format!(
                    "wrong argument count for {name}; parameterized branches need explicit arguments"
                )));
            }
            return Ok(());
        };
        if arguments.len() != parameters.len() {
            return Err(target
                .span
                .error(format!("wrong argument count for {name}")));
        }
        for (argument, parameter) in arguments.iter().zip(parameters) {
            let actual = self.expr(argument, &Env::new(), false)?;
            self.model
                .types
                .unify_found_first(actual, parameter, &argument.span)?;
        }
        Ok(())
    }

    pub(super) fn fairness_frame(&self, fairness: &Fairness<'_>) -> Result<()> {
        let Some(variables) = fairness.variables else {
            return Ok(());
        };
        let mut names = BTreeSet::new();
        for variable in variables {
            if !names.insert(variable.name.as_str()) {
                return Err(variable
                    .span
                    .error(format!("duplicate fairness variable {}", variable.name)));
            }
            if !self.indices.get(&variable.name).is_some_and(|index| {
                matches!(self.declarations[*index].kind, DeclKind::State { .. })
            }) {
                return Err(variable
                    .span
                    .error(format!("unknown state {}", variable.name)));
            }
        }
        let named = match &fairness.target.kind {
            ExprKind::Call(callee, _) => callee,
            _ => fairness.target,
        };
        let target = call_name(named).expect("checked fairness target");
        let mut writes = BTreeSet::new();
        collect_action_writes(
            &target,
            self.declarations,
            &self.indices,
            &mut BTreeSet::new(),
            &mut writes,
        );
        if variables
            .iter()
            .any(|variable| writes.contains(variable.name.as_str()))
        {
            return Ok(());
        }
        let listed = variables
            .iter()
            .map(|variable| variable.name.as_str())
            .collect::<Vec<_>>();
        let detail = if listed.len() == 1 {
            listed[0].to_string()
        } else {
            listed.join(", ")
        };
        Err(fairness.span.error(format!(
            "fairness on ({detail}) can never be satisfied: {target} never writes {detail}"
        )))
    }
}
