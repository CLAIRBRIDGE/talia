use super::*;
use crate::backend::EmitterFacts;
use tla::FactClass;

pub(crate) const FACT_PREFIX: &str = "talia internal: emitter fact failed";

impl Lowering<'_> {
    pub(super) fn proofs_on(&self) -> bool {
        self.tla_passes.facts != EmitterFacts::NoProofs
    }

    pub(super) fn facts_on(&self) -> bool {
        self.tla_passes.facts == EmitterFacts::Facts
    }

    pub(super) fn record(&mut self, rule: &'static str, class: FactClass, fact: Option<TlaId>) {
        if self.module.rewrites.is_some() {
            let origin = self.origin.clone();
            self.note_ledger(rule, class, &origin);
        }
        self.module.ledger.entries.push(tla::Fact {
            rule,
            class,
            origin: self.origin.clone(),
            fact,
        });
    }

    pub(super) fn removed(&mut self, rule: &'static str, class: FactClass) -> bool {
        self.record(rule, class, None);
        self.facts_on()
    }

    pub(super) fn as_fact(&mut self, rule: &str, message: TextId) -> TextId {
        let text = self.texts[message.0].clone();
        let rest = text.strip_prefix("Talia ").unwrap_or(&text);
        self.text(format!("{FACT_PREFIX}: {rule} at {rest}"))
    }

    pub(super) fn fact_text(&mut self, restore: bool, rule: &str, message: TextId) -> TextId {
        if restore {
            self.as_fact(rule, message)
        } else {
            message
        }
    }

    pub(super) fn fact_assertion(&mut self, rule: &str, condition: TlaId) -> TlaId {
        let message = self.message("the proof does not hold");
        let message = self.as_fact(rule, message);
        if let Some(entry) = self.module.ledger.entries.last_mut()
            && entry.rule == rule
            && entry.fact.is_none()
        {
            entry.fact = Some(condition);
        }
        self.assertion(condition, message)
    }

    pub(super) fn fact_guard(&mut self, rule: &str, condition: TlaId, value: TlaId) -> TlaId {
        let checked = self.fact_assertion(rule, condition);
        self.if_then_else(checked, value, value)
    }

    pub(super) fn emitter_facts(&mut self, type_ok: TlaId) -> TlaId {
        let source = self.source;
        let saved = self.origin.clone();
        let ranged = source
            .states
            .iter()
            .copied()
            .filter(|state| {
                let ty = source.symbol(*state).ty.as_ref().unwrap();
                let refinement = source.refinements.get(state).cloned().unwrap_or_default();
                self.has_ranges(ty, &refinement, &mut std::collections::BTreeSet::new())
            })
            .collect::<Vec<_>>();
        if self.range_proofs_on() {
            for state in &ranged {
                self.origin = source.symbol(*state).origin.clone();
                self.record("type-ok-range", FactClass::State, None);
            }
        }
        if !self.apalache && self.proofs_on() {
            for (state, _) in &source.fixed_domains {
                self.origin = source.symbol(*state).origin.clone();
                self.record("type-ok-domain", FactClass::State, None);
            }
        }
        if !self.facts_on() {
            self.origin = saved;
            return type_ok;
        }
        let mut facts = vec![];
        for (state, domain) in &source.fixed_domains {
            self.origin = source.symbol(*state).origin.clone();
            let name = self.name(*state);
            let actual = self.domain(name);
            let expected = self.expression(*domain);
            let fact = self.equal(actual, expected);
            facts.push(self.state_fact("fixed-domain", fact));
        }
        let (rows, subsets) = self.key_proofs.state_facts();
        for (state, row) in rows {
            let Some((_, outer)) = source.fixed_domains.iter().find(|(s, _)| *s == state) else {
                continue;
            };
            let ValueType::Map(key, _) = source.symbol(state).ty.clone().unwrap() else {
                continue;
            };
            self.origin = source.symbol(state).origin.clone();
            let binder = self.fresh(key.as_ref().clone());
            let map = self.name(state);
            let read = self.name(binder);
            let item = self.index(map, read);
            let actual = self.domain(item);
            let expected = self.expression(row);
            let body = self.equal(actual, expected);
            let domain = self.expression(*outer);
            let fact = self.all(binder, domain, body);
            facts.push(self.state_fact("row-domain", fact));
        }
        for (state, target) in subsets {
            self.origin = source.symbol(state).origin.clone();
            let set = self.name(state);
            let target = self.expression(target);
            let subset = self.node(tla::Kind::Binary(tla::Binary::SubsetEq, set, target));
            facts.push(self.state_fact("state-subset", subset));
        }
        for state in ranged {
            self.origin = source.symbol(state).origin.clone();
            let ty = source.symbol(state).ty.clone().unwrap();
            let refinement = source.refinements.get(&state).cloned().unwrap_or_default();
            let value = self.name(state);
            let fact = self.range_predicate(&ty, &refinement, value);
            facts.push(self.state_fact("state-range", fact));
        }
        self.origin = saved.clone();
        let all = if facts.is_empty() {
            self.truth()
        } else {
            self.node(tla::Kind::And(facts))
        };
        let symbol = self.special("TaliaEmitterFacts", Some(ValueType::Bool));
        self.define(symbol, vec![], all, false, false);
        self.constant_facts();
        self.origin = saved;
        if self.apalache {
            return type_ok;
        }
        let facts = self.name(symbol);
        self.node(tla::Kind::And(vec![type_ok, facts]))
    }

    fn state_fact(&mut self, name: &str, fact: TlaId) -> TlaId {
        if self.apalache {
            fact
        } else {
            self.fact_assertion(name, fact)
        }
    }

    fn constant_facts(&mut self) {
        if self.apalache || self.module.ledger.sets.is_empty() {
            return;
        }
        let sets = std::mem::take(&mut self.module.ledger.sets);
        let saved = self.origin.clone();
        let mut conjuncts = vec![];
        for set in sets {
            self.origin = self.module.expressions[set.0].origin.clone();
            let same = self.equal(set, set);
            conjuncts.push(self.fact_assertion("total-constant", same));
        }
        self.origin = saved;
        let value = self.node(tla::Kind::And(conjuncts));
        let symbol = self.special("TaliaEmitterAssumptions", Some(ValueType::Bool));
        self.define(symbol, vec![], value, false, true);
    }

    pub(super) fn keep_constant_sets(&mut self, form: TlaId) {
        if !self.facts_on() {
            return;
        }
        let mut pending = vec![form];
        while let Some(id) = pending.pop() {
            match self.module.expressions[id.0].kind.clone() {
                tla::Kind::FunctionSet { domain, range } => {
                    self.module.ledger.sets.push(domain);
                    pending.push(range);
                }
                tla::Kind::RecordSet(fields) => pending.extend(fields.into_iter().map(|f| f.1)),
                tla::Kind::Binary(tla::Binary::Union, left, right) => pending.extend([left, right]),
                tla::Kind::Binary(tla::Binary::Difference, _, removed) => pending.push(removed),
                tla::Kind::Binary(tla::Binary::In | tla::Binary::SubsetEq, _, set) => {
                    pending.push(set)
                }
                tla::Kind::Unary(tla::Unary::PowerSet, set) => pending.push(set),
                tla::Kind::Call(function, arguments)
                    if matches!(
                        self.module.expressions[function.0].kind,
                        tla::Kind::Builtin(tla::Builtin::Seq)
                    ) =>
                {
                    pending.extend(arguments)
                }
                tla::Kind::And(parts) => pending.extend(parts),
                tla::Kind::Builtin(_) | tla::Kind::Literal(_) => {}
                _ if self.reads_constants_only(id) => self.module.ledger.sets.push(id),
                _ => {}
            }
        }
    }

    fn reads_constants_only(&self, id: TlaId) -> bool {
        use source::SymbolKind as K;
        let mut names = std::collections::BTreeSet::new();
        let mut bound = std::collections::BTreeSet::new();
        let mut pending = vec![id];
        while let Some(id) = pending.pop() {
            let mut kind = self.module.expressions[id.0].kind.clone();
            match kind {
                tla::Kind::Name(symbol) => {
                    names.insert(symbol);
                }
                tla::Kind::Prime(_) | tla::Kind::After(_) => return false,
                _ => {}
            }
            bound.extend(super::sharing::bound(&kind));
            super::sharing::children(&mut kind, |child| pending.push(*child));
        }
        names.difference(&bound).all(|symbol| {
            symbol.0 < self.source.symbols.len()
                && matches!(
                    self.source.symbol(*symbol).kind,
                    K::Constant | K::Parameter | K::Function | K::Enum | K::Record
                )
        })
    }
}
