use super::super::sharing::children;
use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

mod facts;
mod forms;
mod known;
mod lets;
mod rewrite;
mod rules;
mod scan;
mod texts;
use known::{Facts, Known};
use scan::{pass_through, prime_free, primed_names};

struct Simplify<'a, 'b> {
    lowering: &'a mut Lowering<'b>,
    definitions: BTreeMap<SymbolId, (usize, TlaId)>,
    through: BTreeMap<SymbolId, SymbolId>,
    prime_free: BTreeSet<SymbolId>,
    primed: BTreeSet<SymbolId>,
    facts: Facts,
    memo: HashMap<(usize, Known), TlaId>,
    fewest: std::cell::RefCell<HashMap<usize, usize>>,
    temporal_names: BTreeSet<SymbolId>,
    temporal_memo: std::cell::RefCell<HashMap<usize, bool>>,
    visits: usize,
    changed: bool,
}

pub(super) fn run(lowering: &mut Lowering<'_>) {
    let definitions = lowering
        .module
        .definitions
        .iter()
        .map(|definition| {
            (
                definition.name,
                (definition.parameters.len(), definition.value),
            )
        })
        .collect::<BTreeMap<_, _>>();
    let through = pass_through(&lowering.module);
    let prime_free = prime_free(&lowering.module);
    let primed = primed_names(&lowering.module, &prime_free);
    let mut temporal_names = BTreeSet::new();
    loop {
        let mut memo = HashMap::new();
        let found: Vec<SymbolId> = definitions
            .iter()
            .filter(|(name, (_, value))| {
                !temporal_names.contains(*name)
                    && holds_temporal(&lowering.module, *value, &temporal_names, &mut memo)
            })
            .map(|(name, _)| *name)
            .collect();
        if found.is_empty() {
            break;
        }
        temporal_names.extend(found);
    }
    let mut pass = Simplify {
        lowering,
        definitions,
        through,
        prime_free,
        primed,
        facts: Facts::default(),
        memo: HashMap::new(),
        fewest: Default::default(),
        temporal_names,
        temporal_memo: Default::default(),
        visits: 0,
        changed: false,
    };
    for index in 0..pass.lowering.module.definitions.len() {
        let root = pass.lowering.module.definitions[index].value;
        let value = pass.rewrite(root, &Known::default());
        pass.lowering.module.definitions[index].value = value;
    }
    let changed = pass.changed;
    lowering.module.text_moved |= changed;
}

pub(in crate::backend::lower) fn prime_form(kind: &tla::Kind) -> bool {
    use tla::Kind as K;
    matches!(
        kind,
        K::After(_)
            | K::Enabled(_)
            | K::Stutter { .. }
            | K::TemporalStep { .. }
            | K::Fairness { .. }
            | K::Unary(
                tla::Unary::Unchanged | tla::Unary::Always | tla::Unary::Eventually,
                _
            )
    )
}

impl Simplify<'_, '_> {
    fn temporal(&self, id: TlaId) -> bool {
        holds_temporal(
            &self.lowering.module,
            id,
            &self.temporal_names,
            &mut self.temporal_memo.borrow_mut(),
        )
    }

    fn table(&self, id: TlaId) -> bool {
        self.table_within(id, 8)
    }

    fn table_within(&self, id: TlaId, depth: usize) -> bool {
        use tla::Kind as K;
        if depth == 0 {
            return false;
        }
        match self.kind(id) {
            K::Name(symbol) => {
                (!self.lowering.nested && self.lowering.module.variables.contains(symbol))
                    || matches!(self.definitions.get(symbol),
                        Some((0, value)) if self.table_within(*value, depth - 1))
            }
            K::Index(value, _) | K::Field(value, _) => self.table_within(*value, depth - 1),
            K::FunctionExcept { source, .. } => self.table_within(*source, depth - 1),
            K::FunctionLiteral(_) | K::Binary(tla::Binary::Override, ..) => true,
            _ => false,
        }
    }

    fn kind(&self, id: TlaId) -> &tla::Kind {
        &self.lowering.module.expressions[id.0].kind
    }

    fn truth(&self, id: TlaId) -> Option<bool> {
        match self.kind(id) {
            tla::Kind::Literal(tla::Literal::Bool(value)) => Some(*value),
            _ => None,
        }
    }

    fn literal(&mut self, value: bool, at: TlaId) -> TlaId {
        self.changed = true;
        let origin = self.lowering.module.expressions[at.0].origin.clone();
        self.lowering
            .module
            .push(tla::Kind::Literal(tla::Literal::Bool(value)), &origin)
    }

    fn replace(&mut self, old: TlaId, kind: tla::Kind) -> TlaId {
        self.changed = true;
        let origin = self.lowering.module.expressions[old.0].origin.clone();
        let new = self.lowering.module.push(kind, &origin);
        self.lowering.inlined_copies.push((old, new));
        new
    }

    fn removal(&mut self, rule: &'static str, class: tla::FactClass, at: TlaId) -> bool {
        let origin = self.lowering.module.expressions[at.0].origin.clone();
        self.lowering.note_ledger(rule, class, &origin);
        self.lowering.module.ledger.entries.push(tla::Fact {
            rule,
            class,
            origin,
            fact: None,
        });
        self.lowering.facts_on()
    }

    fn fact_check(&mut self, rule: &str, at: TlaId, condition: TlaId, known: &Known) -> TlaId {
        self.changed = true;
        let condition = self.with_aliases(condition, known);
        let origin = self.lowering.module.expressions[at.0].origin.clone();
        let text = tla_plain_text(&format!(
            "{}: {rule} at {}:{}:{}: the proof does not hold",
            super::super::facts::FACT_PREFIX,
            diagnostic_text(&origin.file),
            origin.line,
            origin.column
        ));
        let module = &mut self.lowering.module;
        let message = module.push(tla::Kind::Literal(tla::Literal::String(text)), &origin);
        let assert = module.push(tla::Kind::Builtin(tla::Builtin::Assert), &origin);
        if let Some(entry) = module.ledger.entries.last_mut() {
            entry.fact = Some(condition);
        }
        module.push(tla::Kind::Call(assert, vec![condition, message]), &origin)
    }

    fn logging(&self) -> bool {
        self.lowering.module.rewrites.is_some()
    }

    fn note(
        &mut self,
        rule: &'static str,
        before: crate::backend::rewrites::Before,
        after: TlaId,
        parts: impl FnOnce() -> Vec<(TlaId, TlaId)>,
    ) -> TlaId {
        self.lowering.note_rewrite(rule, before, after, parts);
        after
    }

    fn internal_check(&self, id: TlaId) -> bool {
        let tla::Kind::Call(function, arguments) = self.kind(id) else {
            return false;
        };
        matches!(
            self.kind(*function),
            tla::Kind::Builtin(tla::Builtin::Assert)
        ) && arguments.get(1).is_some_and(|message| {
            matches!(self.kind(*message), tla::Kind::Literal(tla::Literal::String(text))
                    if text.starts_with(super::super::facts::FACT_PREFIX))
        })
    }

    fn with_aliases(&mut self, id: TlaId, known: &Known) -> TlaId {
        if !self.facts.has_aliases(known) {
            return id;
        }
        let mut kind = self.kind(id).clone();
        if let tla::Kind::Name(name) = kind
            && let Some(alias) = self.facts.alias(known, name)
        {
            return self.stands_for(id, TlaId(alias));
        }
        let mut changed = false;
        children(&mut kind, |child| {
            let next = self.with_aliases(*child, known);
            changed |= next != *child;
            *child = next;
        });
        if changed { self.replace(id, kind) } else { id }
    }

    fn stands_for(&mut self, old: TlaId, new: TlaId) -> TlaId {
        if old != new {
            self.changed = true;
            if !matches!(
                self.kind(new),
                tla::Kind::Name(_) | tla::Kind::Literal(_) | tla::Kind::Builtin(_)
            ) {
                self.lowering.inlined_copies.push((old, new));
            }
        }
        new
    }
}

fn holds_temporal(
    module: &tla::Module,
    id: TlaId,
    names: &BTreeSet<SymbolId>,
    memo: &mut HashMap<usize, bool>,
) -> bool {
    use tla::Kind as K;
    let mut pending = vec![(id, false)];
    while let Some((id, expanded)) = pending.pop() {
        if memo.contains_key(&id.0) {
            continue;
        }
        #[cfg(all(test, not(feature = "counters")))]
        crate::test_allocation::note_temporal_visit();
        let mut kind = module.expressions[id.0].kind.clone();
        let own = match &kind {
            K::Unary(tla::Unary::Always | tla::Unary::Eventually, _)
            | K::Stutter { .. }
            | K::TemporalStep { .. }
            | K::Fairness { .. } => true,
            K::Name(symbol) => names.contains(symbol),
            _ => false,
        };
        if own {
            memo.insert(id.0, true);
            continue;
        }
        let mut parts = vec![];
        children(&mut kind, |child| parts.push(*child));
        if expanded {
            let found = parts.iter().any(|child| memo[&child.0]);
            memo.insert(id.0, found);
        } else {
            pending.push((id, true));
            pending.extend(
                parts
                    .into_iter()
                    .filter(|child| !memo.contains_key(&child.0))
                    .map(|child| (child, false)),
            );
        }
    }
    memo[&id.0]
}
