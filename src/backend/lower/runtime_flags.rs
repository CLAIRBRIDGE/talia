use super::*;

type RuntimeEntry = (RuntimeUse, TlaId, RuntimeTarget);

#[derive(Clone, PartialEq)]
enum RuntimeTarget {
    Every,
    Property(String),
    Spec(String),
}

fn ordinary_requires_error(message: &str) -> bool {
    message.contains(": call to '") && message.ends_with(" violates requires")
}

impl Lowering<'_> {
    pub(super) fn guard_requires_error_type_checks(&mut self, checks: TlaId) -> TlaId {
        let names = self
            .module
            .runtime_checks
            .iter()
            .filter(|check| {
                ordinary_requires_error(&check.message)
                    || self
                        .runtime
                        .primed_write_checks
                        .contains(&(check.message.clone(), check.source.clone()))
            })
            .map(|check| check.flag.as_str())
            .collect::<std::collections::BTreeSet<_>>();
        let trivial = match &self.module.expressions[checks.0].kind {
            tla::Kind::And(values) => values.is_empty(),
            tla::Kind::Literal(tla::Literal::Bool(value)) => *value,
            _ => false,
        };
        let flags = self
            .module
            .variables
            .iter()
            .copied()
            .filter(|symbol| {
                names.contains(self.module.symbols[symbol.0].generated_name.as_str())
                    || (!trivial && self.init_runtime_flags.contains(symbol))
            })
            .collect::<Vec<_>>();
        if flags.is_empty() {
            return checks;
        }
        let flags = flags.into_iter().map(|flag| self.name(flag)).collect();
        let failed = self.node(tla::Kind::Or(flags));
        let truth = self.truth();
        self.if_then_else(failed, truth, checks)
    }

    #[allow(clippy::too_many_arguments)]
    fn add_runtime_uses(
        &self,
        uses: &mut Vec<(String, ast::Span, Vec<RuntimeEntry>)>,
        indices: &mut std::collections::HashMap<(String, ast::Span), usize>,
        sequence: &mut Vec<usize>,
        found: Vec<FoundRuntimeCheck>,
        use_kind: RuntimeUse,
        target: RuntimeTarget,
    ) {
        for check in found {
            if crate::backend::text_stop::stopped() {
                return;
            }
            let key = (check.message.clone(), check.source.clone());
            let entry = (use_kind, check.bad, target.clone());
            if let Some(&index) = indices.get(&key) {
                sequence.push(index);
                let written = uses[index].2.iter().any(|(kind, bad, written)| {
                    *kind == use_kind && *written == target && self.runtime_same(*bad, check.bad)
                });
                if !written {
                    uses[index].2.push(entry);
                }
            } else {
                indices.insert(key, uses.len());
                sequence.push(uses.len());
                uses.push((check.message, check.source, vec![entry]));
            }
        }
    }

    fn runtime_spec_roots(&mut self) -> Vec<(TlaId, RuntimeUse, RuntimeTarget)> {
        let source = self.source;
        let mut roots = Vec::new();
        for definition in &source.definitions {
            let source::DefinitionKind::Spec {
                constraints,
                action_constraints,
                view,
                ..
            } = &definition.kind
            else {
                continue;
            };
            let spec = RuntimeTarget::Spec(source.symbol(definition.symbol).source_name.clone());
            for symbol in constraints.iter().chain(view) {
                let value = self.name(*symbol);
                roots.push((value, RuntimeUse::Property, spec.clone()));
            }
            for constraint in action_constraints {
                let value = self.expression(*constraint);
                roots.push((value, RuntimeUse::StepProperty, spec.clone()));
            }
        }
        roots
    }

    pub(super) fn add_apalache_runtime_flags(&mut self, checked: &Checked, frame: SymbolId) {
        let refinement_helpers = checked
            .declarations
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                ast::DeclKind::Spec { refinements, .. } => Some(refinements),
                _ => None,
            })
            .flatten()
            .flat_map(|refinement| [refinement.init.clone(), refinement.step.clone()])
            .flatten()
            .collect::<std::collections::BTreeSet<_>>();
        let init = self.source.definitions.iter().find_map(|definition| {
            matches!(definition.kind, source::DefinitionKind::Init(_)).then_some(definition.symbol)
        });
        let step = self
            .source
            .symbols
            .iter()
            .enumerate()
            .find_map(|(index, symbol)| {
                (symbol.source_name == "step" && symbol.kind == source::SymbolKind::Action)
                    .then_some(SymbolId(index))
            });
        let mut roots = Vec::new();
        for definition in &self.module.definitions {
            let use_kind = if Some(definition.name) == init {
                Some(RuntimeUse::Init)
            } else if Some(definition.name) == step {
                Some(RuntimeUse::Step)
            } else if definition.name.0 < self.source.symbols.len()
                && self.source.symbol(definition.name).kind == source::SymbolKind::Property
            {
                Some(if self.runtime_reads(definition.value, true) {
                    RuntimeUse::StepProperty
                } else {
                    RuntimeUse::Property
                })
            } else {
                None
            };
            if let Some(use_kind) = use_kind {
                let name = &self.source.symbol(definition.name).source_name;
                let target = if matches!(use_kind, RuntimeUse::Property | RuntimeUse::StepProperty)
                    && !refinement_helpers.contains(name)
                {
                    RuntimeTarget::Property(name.clone())
                } else {
                    RuntimeTarget::Every
                };
                roots.push((definition.value, use_kind, target));
            }
        }
        roots.extend(self.runtime_spec_roots());
        let mut uses: Vec<(String, ast::Span, Vec<RuntimeEntry>)> = Vec::new();
        let mut use_indices = std::collections::HashMap::<(String, ast::Span), usize>::new();
        let mut sequences = Vec::new();
        let walk_span = crate::observe::span("runtime-walk");
        for (root, use_kind, target) in roots {
            let active = self.truth();
            let found = self.runtime_checks_in(root, active);
            let mut sequence = Vec::new();
            self.add_runtime_uses(
                &mut uses,
                &mut use_indices,
                &mut sequence,
                found,
                use_kind,
                target,
            );
            sequences.push(sequence);
        }
        for (target, use_kind) in [(step, RuntimeUse::Step), (init, RuntimeUse::Init)] {
            let Some(target) = target else { continue };
            let body = self.source.definitions.iter().find_map(|definition| {
                (definition.symbol == target)
                    .then_some(&definition.kind)
                    .and_then(|kind| match kind {
                        source::DefinitionKind::Action { body, .. }
                        | source::DefinitionKind::Init(body) => Some(*body),
                        _ => None,
                    })
            });
            let Some(body) = body else { continue };
            let active = self.truth();
            let found = self.runtime_choice_checks_in_action(
                body,
                active,
                &mut std::collections::BTreeSet::new(),
            );
            let mut sequence = Vec::new();
            self.add_runtime_uses(
                &mut uses,
                &mut use_indices,
                &mut sequence,
                found,
                use_kind,
                RuntimeTarget::Every,
            );
            sequences.push(sequence);
        }
        drop(walk_span);
        if crate::backend::text_stop::check_now().is_err() {
            return;
        }
        let _flags_span = crate::observe::span("runtime-flags");
        self.retire_write_checks();
        if uses.is_empty() {
            return;
        }
        let order = super::runtime_order::flag_order(uses.len(), &sequences);
        let mut slots = uses.into_iter().map(Some).collect::<Vec<_>>();
        let uses = order
            .into_iter()
            .map(|index| slots[index].take().expect("each flag once"))
            .collect::<Vec<_>>();
        let runtime_roots = uses
            .iter()
            .flat_map(|(_, _, entries)| entries.iter().map(|(_, bad, _)| *bad))
            .collect::<Vec<_>>();
        let hoist_span = crate::observe::span("runtime-hoist");
        self.hoist_runtime_dependencies(&runtime_roots, init, step);
        drop(hoist_span);
        if crate::backend::text_stop::check_now().is_err() {
            return;
        }

        let mut flags = Vec::new();
        for (index, (message, source, entries)) in uses.iter().enumerate() {
            self.origin = source.clone();
            let flag_name = crate::artifact::runtime_flag(index);
            let invariant_name = crate::artifact::runtime_invariant(index);
            let flag = self.special(&flag_name, Some(ValueType::Bool));
            self.module.variables.push(flag);
            flags.push(flag);
            let names = |pick: fn(&RuntimeTarget) -> Option<&String>| {
                let names = entries
                    .iter()
                    .map(|(_, _, target)| pick(target).cloned())
                    .collect::<Option<std::collections::BTreeSet<_>>>();
                names.map_or_else(Vec::new, |names| names.into_iter().collect())
            };
            self.module
                .runtime_checks
                .push(crate::artifact::RuntimeCheck {
                    flag: flag_name,
                    invariant: invariant_name.clone(),
                    message: message.clone(),
                    source: source.clone(),
                    properties: names(|target| match target {
                        RuntimeTarget::Property(name) => Some(name),
                        _ => None,
                    }),
                    specs: names(|target| match target {
                        RuntimeTarget::Spec(name) => Some(name),
                        _ => None,
                    }),
                });
            let current = self.name(flag);
            let value = self.not(current);
            let invariant = self.special(&invariant_name, Some(ValueType::Bool));
            self.define(invariant, vec![], value, false, false);
        }

        let property_bad = |this: &mut Self, entries: &[RuntimeEntry], step: bool| {
            let values = entries
                .iter()
                .filter_map(|(kind, value, _)| match kind {
                    RuntimeUse::Property if step => Some(this.prime_runtime_condition(*value)),
                    RuntimeUse::Property => Some(*value),
                    RuntimeUse::StepProperty if step => Some(*value),
                    _ => None,
                })
                .collect::<Vec<_>>();
            this.node(tla::Kind::Or(values))
        };
        let mut default_values = Vec::new();
        let rebuild_span = crate::observe::span("runtime-rebuild");
        for (target, kind) in [(init, RuntimeUse::Init), (step, RuntimeUse::Step)] {
            let Some(target) = target else { continue };
            let Some(position) = self
                .module
                .definitions
                .iter()
                .position(|definition| definition.name == target)
            else {
                continue;
            };
            let original = self.module.definitions[position].value;
            let fallback_failures = uses
                .iter()
                .flat_map(|(message, origin, entries)| {
                    entries.iter().map(move |entry| (message, origin, entry))
                })
                .filter(|(_, _, (use_kind, _, _))| *use_kind == kind)
                .filter(|(message, _, (_, bad, _))| {
                    ordinary_requires_error(message)
                        || (kind == RuntimeUse::Step && !self.runtime_reads(*bad, true))
                        || (kind == RuntimeUse::Init && !self.runtime_reads(*bad, false))
                })
                .collect::<Vec<_>>();
            if kind == RuntimeUse::Step {
                self.replace_guarded_updates(
                    fallback_failures
                        .iter()
                        .map(|(message, origin, _)| (*message, *origin)),
                );
            }
            let fallback_failures = fallback_failures
                .into_iter()
                .map(|(_, _, (_, bad, _))| *bad)
                .collect::<Vec<_>>();
            if kind == RuntimeUse::Init {
                for ((_, _, entries), flag) in uses.iter().zip(&flags) {
                    if entries.iter().any(|(use_kind, bad, _)| {
                        *use_kind == kind && fallback_failures.contains(bad)
                    }) {
                        self.init_runtime_flags.push(*flag);
                    }
                }
            }
            let failures = uses
                .iter()
                .zip(&flags)
                .map(|((_, _, entries), flag)| {
                    let mut failures = entries
                        .iter()
                        .filter(|(use_kind, _, _)| *use_kind == kind)
                        .map(|(_, bad, _)| *bad)
                        .collect::<Vec<_>>();
                    failures.push(property_bad(self, entries, kind == RuntimeUse::Step));
                    let failure = self.node(tla::Kind::Or(failures));
                    let early = !self.runtime_reads(failure, kind == RuntimeUse::Step);
                    (*flag, entries, failure, early)
                })
                .collect::<Vec<_>>();
            let mut read_flags = Vec::new();
            let mut read = Vec::new();
            for bad in fallback_failures {
                let flag = failures.iter().find(|(_, entries, _, _)| {
                    entries
                        .iter()
                        .any(|(use_kind, entry, _)| *use_kind == kind && *entry == bad)
                });
                match flag {
                    Some((flag, _, _, true)) if !read_flags.contains(flag) => {
                        read_flags.push(*flag)
                    }
                    Some((_, _, _, true)) => {}
                    _ => read.push(bad),
                }
            }
            let fallback_failures = read_flags
                .iter()
                .map(|flag| match kind {
                    RuntimeUse::Step => self.prime(*flag),
                    _ => self.name(*flag),
                })
                .chain(read)
                .collect::<Vec<_>>();
            let original = if fallback_failures.is_empty() {
                original
            } else {
                let failed = self.node(tla::Kind::Or(fallback_failures));
                let mut defaults = Vec::new();
                for variable in self.module.variables.clone() {
                    if flags.contains(&variable)
                        || (kind == RuntimeUse::Step && Some(variable) == self.stop_flag)
                    {
                        continue;
                    }
                    let current = self.name(variable);
                    let assignment = if kind == RuntimeUse::Init {
                        let ty = self.module.symbols[variable.0]
                            .ty
                            .clone()
                            .expect("typed state");
                        let value = self.default_value(&ty);
                        default_values.push(value);
                        self.equal(current, value)
                    } else {
                        let next = self.prime(variable);
                        self.equal(next, current)
                    };
                    defaults.push(assignment);
                }
                let defaults = self.node(tla::Kind::And(defaults));
                self.if_then_else(failed, defaults, original)
            };
            let mut clauses = vec![];
            let mut later = vec![original];
            for (flag, _, failure, _) in failures {
                let current = self.name(flag);
                let assignment = if kind == RuntimeUse::Init {
                    self.equal(current, failure)
                } else {
                    let next_value = self.or(current, failure);
                    let next = self.prime(flag);
                    self.equal(next, next_value)
                };
                if read_flags.contains(&flag) {
                    clauses.push(assignment);
                } else {
                    later.push(assignment);
                }
            }
            clauses.extend(later);
            self.module.definitions[position].value = self.node(tla::Kind::And(clauses));
        }
        drop(rebuild_span);
        if crate::backend::text_stop::check_now().is_err() {
            return;
        }
        let _defaults_span = crate::observe::span("runtime-defaults");
        self.hoist_runtime_dependencies(&default_values, init, step);

        let names = flags
            .iter()
            .map(|flag| self.name(*flag))
            .collect::<Vec<_>>();
        if let Some(definition) = self
            .module
            .definitions
            .iter()
            .find(|definition| definition.name == frame)
            && let tla::Kind::Tuple(values) = &mut self.module.expressions[definition.value.0].kind
        {
            values.extend(names);
        }
        if let Some(ValueType::Tuple(types)) = &mut self.module.symbols[frame.0].ty {
            *types = types
                .iter()
                .cloned()
                .chain(flags.iter().map(|_| ValueType::Bool))
                .collect();
        }
    }
}
