use super::*;

impl Resolver<'_> {
    pub(super) fn fairness(
        &mut self,
        fairness: crate::check::Fairness<'_>,
    ) -> ast::Result<Vec<Fairness>> {
        let (name, arguments) = match &fairness.target.unparenthesized().kind {
            ast::ExprKind::Name(name) => (name.clone(), None),
            ast::ExprKind::Call(callee, arguments) => (
                call_name(callee).expect("checked fairness target"),
                Some(arguments.as_slice()),
            ),
            _ => unreachable!("checked fairness target"),
        };
        let target = self.globals[&name];
        self.declaration(target)?;
        let strong = fairness.kind == crate::check::FairnessKind::Strong;
        if let Some(arguments) = arguments {
            let arguments = arguments
                .iter()
                .map(|argument| self.expr(argument, &Scope::new()))
                .collect::<ast::Result<_>>()?;
            return Ok(vec![Fairness {
                strong,
                target,
                arguments,
                bounds: vec![],
                variables: self.fairness_variables(fairness.variables)?,
                origin: fairness.span.clone(),
            }]);
        }
        let parameter_count = self
            .output
            .symbol(target)
            .signature
            .as_ref()
            .map(|signature| signature.parameters.len())
            .unwrap_or(0);
        if parameter_count == 0 {
            return Ok(vec![Fairness {
                strong,
                target,
                arguments: vec![],
                bounds: vec![],
                variables: self.fairness_variables(fairness.variables)?,
                origin: fairness.span.clone(),
            }]);
        }
        let step = self.globals["step"];
        let body = self.action_definition(step).expect("resolved step action");
        let mut instances = Vec::new();
        self.find_instances(
            body,
            target,
            &BTreeMap::new(),
            &mut Vec::new(),
            &mut instances,
        );
        if instances.is_empty() {
            return Err(fairness.target.span.error(format!(
                "cannot infer parameter domains for {name} from the step choices; use explicit arguments"
            )));
        }
        let reads_state = |id: &ExprId| self.output.expression(*id).effect.base > Level::Constant;
        if instances.iter().any(|(bounds, arguments)| {
            bounds.iter().map(|(_, domain)| domain).any(reads_state)
                || arguments.iter().any(reads_state)
        }) {
            return Err(fairness.target.span.error(format!(
                "cannot infer parameter domains for {name} from the step choices; a relevant choose domain depends on current state, so choose from a constant set in the step, or write each instance as fair {name}(args)"
            )));
        }
        let mut seen = std::collections::BTreeSet::new();
        instances.retain(|(bounds, arguments)| {
            fairness_keys::instance_key(&self.output, bounds, arguments)
                .is_none_or(|key| seen.insert(key))
        });
        Ok(instances
            .into_iter()
            .map(|(bounds, arguments)| Fairness {
                strong,
                target,
                arguments,
                bounds,
                variables: fairness
                    .variables
                    .map(|variables| {
                        variables
                            .iter()
                            .map(|variable| self.globals[&variable.name])
                            .collect()
                    })
                    .unwrap_or_default(),
                origin: fairness.span.clone(),
            })
            .collect())
    }

    pub(super) fn fairness_variables(
        &self,
        variables: Option<&[ast::SpannedName]>,
    ) -> ast::Result<Vec<SymbolId>> {
        variables
            .unwrap_or_default()
            .iter()
            .map(|variable| {
                self.globals.get(&variable.name).copied().ok_or_else(|| {
                    variable
                        .span
                        .error(format!("unknown state {}", variable.name))
                })
            })
            .collect()
    }

    pub(super) fn action_definition(&self, symbol: SymbolId) -> Option<ActionId> {
        self.output.definitions.iter().find_map(|definition| {
            if definition.symbol != symbol {
                return None;
            }
            match definition.kind {
                DefinitionKind::Action { body, .. } => Some(body),
                _ => None,
            }
        })
    }

    pub(super) fn find_instances(
        &mut self,
        body: ActionId,
        target: SymbolId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
        bounds: &mut Vec<(SymbolId, ExprId)>,
        output: &mut Vec<(Vec<(SymbolId, ExprId)>, Vec<ExprId>)>,
    ) {
        match self.output.actions[body.0].kind.clone() {
            ActionKind::Updates(_) => {}
            ActionKind::Guard { body, .. } => {
                self.find_instances(body, target, substitutions, bounds, output)
            }
            ActionKind::Assert { body, .. } => {
                self.find_instances(body, target, substitutions, bounds, output)
            }
            ActionKind::Choice(bodies) => {
                for body in bodies {
                    self.find_instances(body, target, substitutions, bounds, output);
                }
            }
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let domain = self.substitute_expression(domain, substitutions);
                bounds.push((binder, domain));
                self.find_instances(body, target, substitutions, bounds, output);
                bounds.pop();
            }
            ActionKind::Invoke(symbol, arguments) if symbol == target => {
                let arguments = arguments
                    .into_iter()
                    .map(|argument| self.substitute_expression(argument, substitutions))
                    .collect();
                output.push((bounds.clone(), arguments));
            }
            ActionKind::Invoke(symbol, arguments) => {
                if let Some(body) = self.action_definition(symbol) {
                    let parameters = self
                        .output
                        .symbol(symbol)
                        .signature
                        .as_ref()
                        .unwrap()
                        .parameters
                        .clone();
                    let arguments: Vec<_> = arguments
                        .into_iter()
                        .map(|argument| self.substitute_expression(argument, substitutions))
                        .collect();
                    let mut inner = substitutions.clone();
                    inner.extend(parameters.into_iter().zip(arguments));
                    self.find_instances(body, target, &inner, bounds, output);
                }
            }
        }
    }
}

mod fairness_keys;
