use super::*;

impl Lowering<'_> {
    pub(super) fn runtime_choice_checks_in_action(
        &mut self,
        id: CoreActionId,
        active: TlaId,
        visiting: &mut std::collections::BTreeSet<CoreActionId>,
    ) -> Vec<FoundRuntimeCheck> {
        if !visiting.insert(id) {
            return Vec::new();
        }
        let action = self.source.actions[id.0].clone();
        let mut found = match action.kind {
            source::ActionKind::Guard { condition, body } => {
                let condition = self.expression(condition);
                let active = self.and(active, condition);
                self.runtime_choice_checks_in_action(body, active, visiting)
            }
            source::ActionKind::Choice(bodies) => bodies
                .into_iter()
                .flat_map(|body| self.runtime_choice_checks_in_action(body, active, visiting))
                .collect(),
            source::ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let mut checks = Vec::new();
                let set = self.expression(domain);
                if self.source.constant_domain(domain) {
                    let empty = self.node(tla::Kind::Set(Vec::new()));
                    let is_empty = self.equal(set, empty);
                    let origin = self.source.expression(domain).origin.clone();
                    checks.push(FoundRuntimeCheck {
                        bad: self.and(active, is_empty),
                        message: "Talia ".to_string()
                            + &diagnostic_text(&origin.file)
                            + &format!(
                                ":{}:{}: choose has no candidates (empty choice)",
                                origin.line, origin.column
                            ),
                        source: origin,
                    });
                }
                for mut check in self.runtime_choice_checks_in_action(body, active, visiting) {
                    let mut symbols = std::collections::BTreeSet::new();
                    let mut seen = std::collections::BTreeSet::new();
                    self.runtime_symbols_in(check.bad, &mut symbols, &mut seen);
                    if symbols.contains(&binder) {
                        check.bad = self.node(tla::Kind::Quant {
                            universal: false,
                            binder,
                            domain: set,
                            value: check.bad,
                        });
                    }
                    checks.push(check);
                }
                checks
            }
            source::ActionKind::Invoke(symbol, arguments) => {
                let called = self.source.definitions.iter().find_map(|definition| {
                    (definition.symbol == symbol)
                        .then_some(&definition.kind)
                        .and_then(|kind| match kind {
                            source::DefinitionKind::Action { parameters, body } => {
                                Some((parameters.clone(), *body))
                            }
                            source::DefinitionKind::Init(body) => Some((vec![], *body)),
                            _ => None,
                        })
                });
                let Some((parameters, body)) = called else {
                    visiting.remove(&id);
                    return Vec::new();
                };
                let substitutions = parameters
                    .into_iter()
                    .zip(arguments)
                    .map(|(parameter, argument)| (parameter, self.expression(argument)))
                    .collect::<std::collections::BTreeMap<_, _>>();
                let mut checks = self.runtime_choice_checks_in_action(body, active, visiting);
                if !substitutions.is_empty() {
                    for check in &mut checks {
                        let mut memo = std::collections::HashMap::new();
                        check.bad = self.substitute_tla(check.bad, &substitutions, &mut memo);
                    }
                }
                checks
            }
            source::ActionKind::Assert { body, .. } => {
                self.runtime_choice_checks_in_action(body, active, visiting)
            }
            source::ActionKind::Updates(_) => Vec::new(),
        };
        visiting.remove(&id);
        found.shrink_to_fit();
        found
    }
}
