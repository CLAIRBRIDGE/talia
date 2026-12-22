use super::*;

use std::{cell::RefCell, rc::Rc};
type Substitutions = BTreeMap<core::SymbolId, Rc<AnalyzedExpr>>;
type Key = (core::ExprId, Vec<(core::SymbolId, usize)>);
struct Cached {
    value: Rc<AnalyzedExpr>,
    context: BTreeMap<core::SymbolId, bool>,
}

pub(super) struct Expander<'a> {
    model: &'a core::Model,
    fixed_domains: BTreeMap<String, core::ExprId>,
    functions: BTreeMap<core::SymbolId, (&'a [core::SymbolId], core::ExprId)>,
    cache: RefCell<BTreeMap<Key, Vec<Cached>>>,
    reads: RefCell<Vec<BTreeSet<core::SymbolId>>>,
    nodes: RefCell<Vec<Rc<AnalyzedExpr>>>,
}

impl<'a> Expander<'a> {
    pub(super) fn new(model: &'a core::Model) -> Self {
        let mut functions = BTreeMap::new();
        for definition in &model.definitions {
            if let core::DefinitionKind::Function { parameters, body } = &definition.kind {
                functions
                    .entry(definition.symbol)
                    .or_insert((parameters.as_slice(), *body));
            }
        }
        let mut domains = BTreeMap::new();
        for (symbol, domain) in &model.fixed_domains {
            domains.entry(*symbol).or_insert(*domain);
        }
        let mut fixed_domains = BTreeMap::new();
        for symbol in &model.states {
            fixed_domains
                .entry(model.symbol(*symbol).source_name.clone())
                .or_insert_with(|| domains.get(symbol).copied());
        }
        let fixed_domains = fixed_domains
            .into_iter()
            .filter_map(|(name, domain)| domain.map(|domain| (name, domain)))
            .collect();
        Self {
            model,
            fixed_domains,
            functions,
            cache: RefCell::default(),
            reads: RefCell::default(),
            nodes: RefCell::default(),
        }
    }

    pub(super) fn function_body(&self, symbol: core::SymbolId) -> Option<core::ExprId> {
        self.functions.get(&symbol).map(|(_, body)| *body)
    }

    pub(super) fn expression(&self, expression: core::ExprId) -> Rc<AnalyzedExpr> {
        self.expand(expression, &BTreeMap::new(), &mut BTreeSet::new())
    }

    fn expand(
        &self,
        expression: core::ExprId,
        substitutions: &Substitutions,
        active: &mut BTreeSet<core::SymbolId>,
    ) -> Rc<AnalyzedExpr> {
        let key = (
            expression,
            substitutions
                .iter()
                .map(|(symbol, value)| (*symbol, Rc::as_ptr(value) as usize))
                .collect(),
        );
        let cache = self.cache.borrow();
        let cached = cache.get(&key).and_then(|entries| {
            entries.iter().find(|entry| {
                entry
                    .context
                    .iter()
                    .all(|(symbol, present)| active.contains(symbol) == *present)
            })
        });
        if let Some(entry) = cached {
            if let Some(parent) = self.reads.borrow_mut().last_mut() {
                parent.extend(entry.context.keys());
            }
            return entry.value.clone();
        }
        drop(cache);
        let incoming = active.clone();
        self.reads.borrow_mut().push(BTreeSet::new());
        let value = self.expand_inner(expression, substitutions, active);
        let reads = self.reads.borrow_mut().pop().unwrap();
        if let Some(parent) = self.reads.borrow_mut().last_mut() {
            parent.extend(&reads);
        }
        let context = reads
            .into_iter()
            .map(|symbol| (symbol, incoming.contains(&symbol)))
            .collect();
        self.nodes.borrow_mut().push(value.clone());
        self.cache
            .borrow_mut()
            .entry(key)
            .or_default()
            .push(Cached {
                value: value.clone(),
                context,
            });
        value
    }

    fn expand_inner(
        &self,
        expression: core::ExprId,
        substitutions: &Substitutions,
        active: &mut BTreeSet<core::SymbolId>,
    ) -> Rc<AnalyzedExpr> {
        let model = self.model;
        let child = |id, active: &mut BTreeSet<_>| self.expand(id, substitutions, active);
        Rc::new(match &model.expression(expression).kind {
            core::ExprKind::Literal(literal) => AnalyzedExpr::Literal(match literal {
                core::Literal::Int(value) => AnalyzedLiteral::Int(value.clone()),
                core::Literal::Bool(value) => AnalyzedLiteral::Bool(*value),
                core::Literal::String(value) => AnalyzedLiteral::String(value.clone()),
                core::Literal::Enum { owner, variant } => AnalyzedLiteral::Enum {
                    owner: *owner,
                    variant: variant.clone(),
                },
            }),
            core::ExprKind::Name(symbol) => {
                if let Some(value) = substitutions.get(symbol) {
                    return value.clone();
                }
                AnalyzedExpr::Name(*symbol)
            }
            core::ExprKind::Prime(symbol) => AnalyzedExpr::Name(*symbol),
            core::ExprKind::Operator(_)
            | core::ExprKind::Unreachable(_)
            | core::ExprKind::Lambda { .. }
            | core::ExprKind::Apply(..) => AnalyzedExpr::Case(expression),
            core::ExprKind::After(value) => return child(*value, active),
            core::ExprKind::Unary(operator, value) => {
                AnalyzedExpr::Unary(*operator, child(*value, active))
            }
            core::ExprKind::Binary(operator, left, right) => {
                AnalyzedExpr::Binary(*operator, child(*left, active), child(*right, active))
            }
            core::ExprKind::Call(symbol, arguments) => {
                let arguments: Vec<_> = arguments
                    .iter()
                    .map(|argument| child(*argument, active))
                    .collect();
                let helper = self.functions.get(symbol).copied();
                if let Some(reads) = self.reads.borrow_mut().last_mut() {
                    reads.insert(*symbol);
                }
                if let Some((parameters, body)) = helper
                    && parameters.len() == arguments.len()
                    && active.insert(*symbol)
                {
                    let helper_substitutions = parameters
                        .iter()
                        .copied()
                        .zip(arguments)
                        .collect::<BTreeMap<_, _>>();
                    let result = self.expand(body, &helper_substitutions, active);
                    active.remove(symbol);
                    return result;
                } else {
                    AnalyzedExpr::Call(*symbol, arguments)
                }
            }
            core::ExprKind::Builtin(builtin, arguments) => AnalyzedExpr::Builtin(
                *builtin,
                arguments
                    .iter()
                    .map(|argument| child(*argument, active))
                    .collect(),
            ),
            core::ExprKind::Index(value, index) => {
                AnalyzedExpr::Index(child(*value, active), child(*index, active))
            }
            core::ExprKind::Field(..)
            | core::ExprKind::Tuple(..)
            | core::ExprKind::Position(..)
            | core::ExprKind::Record(..)
            | core::ExprKind::Message { .. }
            | core::ExprKind::RecordUpdate { .. }
            | core::ExprKind::MapLiteral(..)
            | core::ExprKind::MapUpdate { .. } => AnalyzedExpr::Case(expression),
            core::ExprKind::Map { binders, value } => AnalyzedExpr::Map {
                binders: binders
                    .iter()
                    .map(|(binder, domain)| (*binder, child(*domain, active)))
                    .collect(),
                value: child(*value, active),
            },
            core::ExprKind::SetFilter { binders, predicate } => AnalyzedExpr::SetFilter {
                binders: binders
                    .iter()
                    .map(|(binder, domain)| (*binder, child(*domain, active)))
                    .collect(),
                predicate: child(*predicate, active),
            },
            core::ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => AnalyzedExpr::SetMap {
                binders: binders
                    .iter()
                    .map(|(binder, domain)| (*binder, child(*domain, active)))
                    .collect(),
                value: child(*value, active),
                predicate: predicate.map(|predicate| child(predicate, active)),
            },
            core::ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => AnalyzedExpr::Quant {
                universal: *universal,
                binder: *binder,
                domain: child(*domain, active),
                value: child(*value, active),
            },
            core::ExprKind::Case { .. } => AnalyzedExpr::Case(expression),
        })
    }
}

impl Expander<'_> {
    pub(super) fn fixed_domain(&self, state: &str) -> Option<Rc<AnalyzedExpr>> {
        let domain = *self.fixed_domains.get(state)?;
        Some(self.expression(domain))
    }
}
