use super::*;
use source::{Binary as B, Builtin as F, ExprKind as E, Literal as L, Pattern};
use std::collections::{BTreeMap, BTreeSet};

mod forms;
mod sets;
pub(crate) use sets::order_dependent_fields;

const FUEL: usize = 12;

#[derive(Clone, Debug, PartialEq)]
enum Step {
    Field(String),
    Key(SymbolId, CoreExprId),
}

#[derive(Clone, Debug)]
struct Path {
    root: SymbolId,
    expression: CoreExprId,
    steps: Vec<Step>,
}

#[derive(Clone, Debug)]
enum TestSet {
    Whole(CoreExprId),
    Singleton(CoreExprId),
    Subset(CoreExprId),
    Fields(BTreeMap<String, TestSet>),
    Variants(Vec<(String, BTreeMap<String, TestSet>)>),
    Function {
        domain: CoreExprId,
        range: Box<TestSet>,
    },
    Any(ValueType),
    Without(ValueType, CoreExprId),
}

type Tests = Vec<(Path, TestSet)>;

fn same_steps(left: &[Step], right: &[Step]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(a, b)| match (a, b) {
            (Step::Field(a), Step::Field(b)) => a == b,
            (Step::Key(a, _), Step::Key(b, _)) => a == b,
            _ => false,
        })
}

impl Lowering<'_> {
    fn total_set(&self, id: CoreExprId) -> bool {
        self.total_constant_set(id)
    }

    fn path(&self, id: CoreExprId) -> Option<Path> {
        match &self.source.expression(id).kind {
            E::Name(symbol) => {
                use source::SymbolKind as K;
                matches!(
                    self.source.symbol(*symbol).kind,
                    K::Local | K::State | K::Constant | K::Parameter
                )
                .then_some(Path {
                    root: *symbol,
                    expression: id,
                    steps: vec![],
                })
            }
            E::Field(value, field) => {
                let mut path = self.path(*value)?;
                path.steps.push(Step::Field(field.clone()));
                Some(path)
            }
            E::Index(map, key) => {
                let E::Name(key) = self.source.expression(*key).kind else {
                    return None;
                };
                let mut path = self.path(*map)?;
                path.steps.push(Step::Key(key, *map));
                Some(path)
            }
            _ => None,
        }
    }

    fn conjunct_tests(&self, id: CoreExprId, fuel: usize) -> Option<Tests> {
        if fuel == 0 {
            return None;
        }
        match &self.source.expression(id).kind {
            E::Literal(L::Bool(true)) => Some(vec![]),
            E::Builtin(F::SetContains, arguments) if self.total_set(arguments[0]) => Some(vec![(
                self.path(arguments[1])?,
                TestSet::Whole(arguments[0]),
            )]),
            E::Builtin(F::SetIsSubset, arguments) if self.total_set(arguments[1]) => Some(vec![(
                self.path(arguments[0])?,
                TestSet::Subset(arguments[1]),
            )]),
            E::Binary(B::Equal, value, constant) if self.total_set(*constant) => {
                Some(vec![(self.path(*value)?, TestSet::Singleton(*constant))])
            }
            E::Binary(B::NotEqual, value, constant)
                if self.total_set(*constant)
                    && self.has_type_set(&self.source.expression(*value).ty) =>
            {
                let ty = self.source.expression(*value).ty.clone();
                Some(vec![(self.path(*value)?, TestSet::Without(ty, *constant))])
            }
            E::Binary(B::And, ..) => self.all_tests(id, fuel),
            E::Binary(B::Or, left, right) => self.absent_or_tests(*left, *right, fuel),
            E::Case { value, arms } => {
                let set = self.case_set(arms, fuel)?;
                Some(vec![(self.path(*value)?, set)])
            }
            E::Call(function, arguments) => {
                let [argument] = arguments.as_slice() else {
                    return None;
                };
                let set = self.call_set(*function, fuel)?;
                Some(vec![(self.path(*argument)?, set)])
            }
            E::Quant {
                universal: true,
                binder,
                domain,
                value,
            } => self.proved_function(*binder, *domain, *value, fuel),
            _ => None,
        }
    }

    fn all_tests(&self, id: CoreExprId, fuel: usize) -> Option<Tests> {
        let mut list = vec![];
        self.conjuncts(id, &mut list);
        let mut tests = vec![];
        let mut index = 0;
        while index < list.len() {
            if let Some(pair) = list
                .get(index + 1)
                .and_then(|next| self.keys_then_all(list[index], *next, fuel))
            {
                tests.push(pair);
                index += 2;
                continue;
            }
            tests.extend(self.conjunct_tests(list[index], fuel - 1)?);
            index += 1;
        }
        Some(tests)
    }

    fn conjuncts(&self, id: CoreExprId, list: &mut Vec<CoreExprId>) {
        if let E::Binary(B::And, left, right) = self.source.expression(id).kind {
            self.conjuncts(left, list);
            self.conjuncts(right, list);
        } else {
            list.push(id);
        }
    }

    fn keys_then_all(
        &self,
        keys: CoreExprId,
        all: CoreExprId,
        fuel: usize,
    ) -> Option<(Path, TestSet)> {
        let E::Binary(B::Equal, left, domain) = self.source.expression(keys).kind else {
            return None;
        };
        let E::Builtin(F::MapKeys, arguments) = &self.source.expression(left).kind else {
            return None;
        };
        let map = self.path(arguments[0])?;
        let E::Quant {
            universal: true,
            binder,
            domain: bound,
            value,
        } = self.source.expression(all).kind
        else {
            return None;
        };
        if !self.total_set(domain) || !self.key_proofs.same(self.source, domain, bound, FUEL) {
            return None;
        }
        let range = self.range_of(&map, binder, value, fuel)?;
        Some((
            map,
            TestSet::Function {
                domain,
                range: Box::new(range),
            },
        ))
    }

    fn proved_function(
        &self,
        binder: SymbolId,
        domain: CoreExprId,
        value: CoreExprId,
        fuel: usize,
    ) -> Option<Tests> {
        if !self.total_set(domain) {
            return None;
        }
        let tests = self.conjunct_tests(value, fuel - 1)?;
        let (first, _) = tests.first()?;
        let position = first
            .steps
            .iter()
            .position(|step| matches!(step, Step::Key(key, _) if *key == binder))?;
        let Step::Key(_, map) = first.steps[position] else {
            return None;
        };
        let actual = self.key_proofs.map_domain(self.source, map)?;
        if !self.key_proofs.same(self.source, actual, domain, FUEL) {
            return None;
        }
        let path = Path {
            root: first.root,
            expression: first.expression,
            steps: first.steps[..position].to_vec(),
        };
        let range = self.range_from(&path, binder, tests)?;
        Some(vec![(
            path,
            TestSet::Function {
                domain,
                range: Box::new(range),
            },
        )])
    }

    fn range_of(
        &self,
        map: &Path,
        binder: SymbolId,
        value: CoreExprId,
        fuel: usize,
    ) -> Option<TestSet> {
        let tests = self.conjunct_tests(value, fuel - 1)?;
        self.range_from(map, binder, tests)
    }

    fn range_from(&self, map: &Path, binder: SymbolId, tests: Tests) -> Option<TestSet> {
        let mut items = vec![];
        let length = map.steps.len();
        for (path, set) in tests {
            if path.root != map.root
                || path.steps.len() <= length
                || !same_steps(&path.steps[..length], &map.steps)
                || !matches!(&path.steps[length], Step::Key(key, _) if *key == binder)
            {
                return None;
            }
            items.push((path.steps[length + 1..].to_vec(), set));
        }
        assemble(items)
    }

    fn absent_or_tests(&self, left: CoreExprId, right: CoreExprId, fuel: usize) -> Option<Tests> {
        let E::Binary(B::Equal, value, constant) = self.source.expression(left).kind else {
            return None;
        };
        let E::Message {
            constructor,
            fields,
        } = &self.source.expression(constant).kind
        else {
            return None;
        };
        if !fields.is_empty() {
            return None;
        }
        let subject = self.path(value)?;
        let ValueType::Record(owner) = self.source.expression(value).ty else {
            return None;
        };
        let constructors = &self.source.records.get(&owner)?.constructors;
        if constructors.len() != 2 {
            return None;
        }
        let (other, _) = constructors.iter().find(|(name, _)| *name != constructor)?;
        let length = subject.steps.len();
        let mut items = vec![];
        for (path, set) in self.conjunct_tests(right, fuel - 1)? {
            if path.root != subject.root
                || path.steps.len() <= length
                || !same_steps(&path.steps[..length], &subject.steps)
            {
                return None;
            }
            items.push((path.steps[length..].to_vec(), set));
        }
        let TestSet::Fields(tested) = assemble(items)? else {
            return None;
        };
        Some(vec![(
            subject,
            TestSet::Variants(vec![
                (constructor.clone(), BTreeMap::new()),
                (other.clone(), tested),
            ]),
        )])
    }

    fn case_set(&self, arms: &[(Pattern, CoreExprId)], fuel: usize) -> Option<TestSet> {
        let mut variants = vec![];
        for (pattern, body) in arms {
            let Pattern::Record {
                constructor,
                bindings,
                tagged: true,
                ..
            } = pattern
            else {
                return None;
            };
            if matches!(
                self.source.expression(*body).kind,
                E::Literal(L::Bool(false))
            ) {
                continue;
            }
            let tests = self.conjunct_tests(*body, fuel - 1)?;
            let mut fields = BTreeMap::new();
            for (field, symbol) in bindings {
                let items = tests
                    .iter()
                    .filter(|(path, _)| path.root == *symbol)
                    .map(|(path, set)| (path.steps.clone(), set.clone()))
                    .collect::<Vec<_>>();
                if !items.is_empty() {
                    fields.insert(field.clone(), assemble(items)?);
                }
            }
            if tests
                .iter()
                .any(|(path, _)| !bindings.iter().any(|(_, symbol)| *symbol == path.root))
            {
                return None;
            }
            variants.push((constructor.clone(), fields));
        }
        Some(TestSet::Variants(variants))
    }

    fn call_set(&self, function: SymbolId, fuel: usize) -> Option<TestSet> {
        let definition = self
            .source
            .definitions
            .iter()
            .find(|definition| definition.symbol == function)?;
        let source::DefinitionKind::Function { parameters, body } = &definition.kind else {
            return None;
        };
        if self
            .source
            .function_contracts
            .get(&function)
            .is_some_and(|contract| contract.requires.is_some() || contract.recursive)
        {
            return None;
        }
        let [parameter] = parameters.as_slice() else {
            return None;
        };
        let refinement = self
            .source
            .refinements
            .get(parameter)
            .cloned()
            .unwrap_or_default();
        let ty = self.source.symbol(*parameter).ty.as_ref()?;
        if self.has_ranges(ty, &refinement, &mut Default::default()) {
            return None;
        }
        let tests = self.conjunct_tests(*body, fuel - 1)?;
        let items = tests
            .into_iter()
            .map(|(path, set)| (path.root == *parameter).then_some((path.steps, set)))
            .collect::<Option<Vec<_>>>()?;
        assemble(items)
    }

    pub(in crate::backend::lower) fn membership(&mut self, id: CoreExprId) -> Option<TlaId> {
        let entries = self.module.ledger.entries.len();
        let form = self.membership_form(id)?;
        if self.module.ledger.entries.len() == entries {
            self.record("membership", tla::FactClass::State, None);
            self.keep_constant_sets(form);
            self.note_lowering("membership", Some(id), form);
        } else {
            self.note_lowering("type-membership", Some(id), form);
        }
        Some(form)
    }

    fn membership_form(&mut self, id: CoreExprId) -> Option<TlaId> {
        let source = self.source;
        let expression = source.expression(id);
        if expression.effect.base > source::Level::State
            || self.key_proofs.after_expressions.contains(&id)
            || expression.ty != ValueType::Bool
        {
            return None;
        }
        match &expression.kind {
            E::Quant {
                universal: true, ..
            } => {
                if let Some(form) = self.type_membership(id).or_else(|| self.subset_form(id)) {
                    return Some(form);
                }
                let tests = self.conjunct_tests(id, FUEL)?;
                let (nodes, worth) = self.group_nodes(tests)?;
                worth.then(|| self.conjoined(nodes))
            }
            E::Case { .. } | E::Call(..) | E::Binary(B::Or, ..) => {
                let tests = self.conjunct_tests(id, FUEL)?;
                let (nodes, worth) = self.group_nodes(tests)?;
                worth.then(|| self.conjoined(nodes))
            }
            E::Binary(B::And, ..) => self.conjunction(id),
            _ => None,
        }
    }
}

fn assemble(items: Vec<(Vec<Step>, TestSet)>) -> Option<TestSet> {
    if items.iter().any(|(steps, _)| steps.is_empty()) {
        return match <[_; 1]>::try_from(items) {
            Ok([(_, set)]) => Some(set),
            Err(_) => None,
        };
    }
    let mut fields = BTreeMap::<String, Vec<(Vec<Step>, TestSet)>>::new();
    for (mut steps, set) in items {
        let Step::Field(field) = steps.remove(0) else {
            return None;
        };
        fields.entry(field).or_default().push((steps, set));
    }
    let mut sets = BTreeMap::new();
    for (field, items) in fields {
        sets.insert(field, assemble(items)?);
    }
    Some(TestSet::Fields(sets))
}
