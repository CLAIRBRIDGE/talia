use super::*;
use crate::backend::core::{
    Binary, Builtin, DefinitionKind, ExprId, ExprKind, Model, Pattern, SymbolId, ValueType,
};

const MESSAGE: &str = "native and TLC can visit the elements of this set in different orders; \
if the body fails on an element that one engine reaches before the deciding element, that \
engine reports the error and the other gives a result";
const HELP: &str = "make the body unable to fail for every element of the set, for example with a total lookup that has a default, or accept that the engines can differ";
const LIBRARY: &str = " (in a library function that this call runs)";

pub(super) fn evaluation_order(model: &Checked) -> Vec<CheckWarning> {
    let Ok(core) = crate::backend::resolve::resolve(model) else {
        return Vec::new();
    };
    let mut places = places(&core);
    places.sort_by(|(left, _), (right, _)| {
        (&left.file, left.line, left.column).cmp(&(&right.file, right.line, right.column))
    });
    let mut lines = BTreeSet::new();
    places
        .into_iter()
        .filter(|(span, _)| lines.insert((span.file.clone(), span.line)))
        .map(|(span, library)| CheckWarning {
            kind: CheckWarningKind::EvaluationOrder,
            message: if library {
                format!("{MESSAGE}{LIBRARY}")
            } else {
                MESSAGE.into()
            },
            help: HELP.into(),
            span,
        })
        .collect()
}

pub(crate) fn places(model: &Model) -> Vec<(Span, bool)> {
    let mut bodies = BTreeMap::new();
    let mut values = BTreeMap::new();
    for definition in &model.definitions {
        match &definition.kind {
            DefinitionKind::Function { body, .. } => {
                bodies.insert(definition.symbol, *body);
            }
            DefinitionKind::Value(body) => {
                bodies.insert(definition.symbol, *body);
                values.insert(definition.symbol, *body);
            }
            _ => {}
        }
    }
    let mut holders = BTreeMap::new();
    for (symbol, body) in &bodies {
        let mut pending = vec![*body];
        while let Some(id) = pending.pop() {
            if holders.insert(id, *symbol).is_none() {
                pending.extend(children(&model.expression(id).kind));
            }
        }
    }
    let reachable = model.reachable_expressions();
    let mut references = BTreeMap::<SymbolId, Vec<ExprId>>::new();
    for id in &reachable {
        if let ExprKind::Call(symbol, _) | ExprKind::Operator(symbol) | ExprKind::Name(symbol) =
            &model.expression(*id).kind
            && bodies.contains_key(symbol)
        {
            references.entry(*symbol).or_default().push(*id);
        }
    }
    let mut output = Vec::new();
    for id in &reachable {
        let Some((domain, body)) = site(model, *id) else {
            continue;
        };
        let domain = &model.expression(domain).ty;
        let origin = &model.expression(*id).origin;
        if !visits_in_another_order(domain) && !library(origin) || !may_fail(model, &values, body) {
            continue;
        }
        if !library(origin) {
            output.push((origin.clone(), false));
            continue;
        }
        let mut pending = holders
            .get(id)
            .map(|holder| (*holder, domain.clone()))
            .into_iter()
            .collect::<Vec<_>>();
        let mut visited = BTreeSet::new();
        while let Some((function, domain)) = pending.pop() {
            if !visited.insert((function, domain.clone())) {
                continue;
            }
            for reference in references.get(&function).into_iter().flatten() {
                let domain = instance(model, *reference, &domain);
                let place = &model.expression(*reference).origin;
                if library(place) {
                    pending.extend(holders.get(reference).map(|holder| (*holder, domain)));
                } else if visits_in_another_order(&domain) {
                    output.push((place.clone(), true));
                }
            }
        }
    }
    output
}

fn instance(model: &Model, reference: ExprId, ty: &ValueType) -> ValueType {
    let ExprKind::Call(function, arguments) = &model.expression(reference).kind else {
        return ty.clone();
    };
    let Some(signature) = &model.symbol(*function).signature else {
        return ty.clone();
    };
    let mut bound = BTreeMap::new();
    for (parameter, argument) in signature.parameters.iter().zip(arguments) {
        if let Some(parameter) = &model.symbol(*parameter).ty {
            bind(parameter, &model.expression(*argument).ty, &mut bound);
        }
    }
    substitute(ty, &bound)
}

fn bind(pattern: &ValueType, actual: &ValueType, bound: &mut BTreeMap<usize, ValueType>) {
    use ValueType as T;
    match (pattern, actual) {
        (T::Variable(id), _) => {
            bound.entry(*id).or_insert_with(|| actual.clone());
        }
        (T::Set(pattern), T::Set(actual)) | (T::List(pattern), T::List(actual)) => {
            bind(pattern, actual, bound)
        }
        (T::Map(key, value), T::Map(actual_key, actual_value)) => {
            bind(key, actual_key, bound);
            bind(value, actual_value, bound);
        }
        (T::Tuple(patterns), T::Tuple(actuals)) => {
            for (pattern, actual) in patterns.iter().zip(actuals.iter()) {
                bind(pattern, actual, bound);
            }
        }
        (T::Function(patterns, result), T::Function(actuals, actual_result)) => {
            for (pattern, actual) in patterns.iter().zip(actuals.iter()) {
                bind(pattern, actual, bound);
            }
            bind(result, actual_result, bound);
        }
        _ => {}
    }
}

fn substitute(ty: &ValueType, bound: &BTreeMap<usize, ValueType>) -> ValueType {
    use ValueType as T;
    let each = |types: &[ValueType]| {
        types
            .iter()
            .map(|t| substitute(t, bound))
            .collect::<Vec<_>>()
    };
    match ty {
        T::Variable(id) => bound.get(id).cloned().unwrap_or_else(|| ty.clone()),
        T::Set(element) => T::Set(std::sync::Arc::new(substitute(element, bound))),
        T::List(element) => T::List(std::sync::Arc::new(substitute(element, bound))),
        T::Map(key, value) => T::Map(
            std::sync::Arc::new(substitute(key, bound)),
            std::sync::Arc::new(substitute(value, bound)),
        ),
        T::Tuple(types) => T::tuple(each(types)),
        T::Function(arguments, result) => T::function(
            each(arguments),
            std::sync::Arc::new(substitute(result, bound)),
        ),
        T::Int | T::Bool | T::String | T::Enum(_) | T::Record(_) => ty.clone(),
    }
}

fn library(span: &Span) -> bool {
    span.file.starts_with("talia:")
}

fn site(model: &Model, id: ExprId) -> Option<(ExprId, ExprId)> {
    match &model.expression(id).kind {
        ExprKind::Quant { domain, value, .. } => Some((*domain, *value)),
        ExprKind::Builtin(Builtin::SetPick, arguments) => {
            match &model.expression(*arguments.first()?).kind {
                ExprKind::SetFilter { binders, predicate } if binders.len() == 1 => {
                    Some((binders[0].1, *predicate))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn visits_in_another_order(domain: &ValueType) -> bool {
    match domain {
        ValueType::Set(element) => !matches!(
            element.as_ref(),
            ValueType::Int | ValueType::Bool | ValueType::Enum(_)
        ),
        _ => true,
    }
}

pub(crate) fn may_fail(model: &Model, values: &BTreeMap<SymbolId, ExprId>, root: ExprId) -> bool {
    let mut pending = vec![root];
    let mut seen = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        if !cannot_fail(model, id) {
            return true;
        }
        let kind = &model.expression(id).kind;
        if let ExprKind::Name(symbol) = kind
            && let Some(body) = values.get(symbol)
        {
            pending.push(*body);
        }
        pending.extend(children(kind));
    }
    false
}

fn cannot_fail(model: &Model, id: ExprId) -> bool {
    use ExprKind as E;
    let expression = model.expression(id);
    match &expression.kind {
        E::Literal(_)
        | E::Name(_)
        | E::Operator(_)
        | E::Lambda { .. }
        | E::Prime(_)
        | E::After(_)
        | E::Unary(..)
        | E::Tuple(_)
        | E::Position(..)
        | E::Quant { .. }
        | E::SetFilter { .. }
        | E::SetMap { .. } => true,
        E::Binary(operator, ..) => binary_cannot_fail(*operator),
        E::Builtin(builtin, _) => builtin_cannot_fail(*builtin),
        E::Field(record, _) => match &model.expression(*record).ty {
            ValueType::Record(owner) => model
                .records
                .get(owner)
                .is_some_and(|record| !record.is_message()),
            _ => false,
        },
        E::Record(_) => unranged(model, &expression.ty, None),
        E::Message { constructor, .. } => unranged(model, &expression.ty, Some(constructor)),
        E::Case { arms, .. } => complete_arms(model, arms),
        E::Call(..)
        | E::Apply(..)
        | E::Index(..)
        | E::RecordUpdate { .. }
        | E::MapLiteral(_)
        | E::MapUpdate { .. }
        | E::Map { .. }
        | E::Unreachable(_) => false,
    }
}

fn binary_cannot_fail(operator: Binary) -> bool {
    use Binary as B;
    match operator {
        B::Add
        | B::Sub
        | B::Mul
        | B::Less
        | B::Greater
        | B::LessEqual
        | B::GreaterEqual
        | B::Equal
        | B::NotEqual
        | B::Equivalent
        | B::And
        | B::Or
        | B::Implies
        | B::Range => true,
        B::Div | B::Mod | B::Pow => false,
    }
}

fn builtin_cannot_fail(builtin: Builtin) -> bool {
    use Builtin as B;
    match builtin {
        B::Min
        | B::Max
        | B::Abs
        | B::Range
        | B::SetEmpty
        | B::SetOf
        | B::SetInsert
        | B::SetContains
        | B::SetIsEmpty
        | B::SetUnion
        | B::SetIntersect
        | B::SetDifference
        | B::SetRemove
        | B::SetIsSubset
        | B::SetSize
        | B::SetToList
        | B::MapKeys
        | B::MapContains
        | B::MapSize
        | B::ListEmpty
        | B::ListOf
        | B::ListAppend
        | B::ListConcat
        | B::ListLength
        | B::ListIsEmpty
        | B::ListContains
        | B::ListToSet => true,
        B::Div
        | B::Mod
        | B::Pow
        | B::SetSubsets
        | B::SetPick
        | B::SetMax
        | B::SetMin
        | B::ChoiceGuard
        | B::MapInsert
        | B::MapSumOn
        | B::ListFirst
        | B::ListRest
        | B::ListFilter
        | B::ListMap
        | B::ListIsPrefix
        | B::ListIsStrictPrefix
        | B::ListRemoveAt
        | B::ListRemoveAll
        | B::ListLongestCommonPrefix
        | B::ListIndexOf
        | B::ListRotate
        | B::ListRotations
        | B::ListLexLeq
        | B::ListPermutations
        | B::ListBounded
        | B::ListMax
        | B::ListMin
        | B::ListIndex
        | B::ListSlice
        | B::FoldSet
        | B::FoldFunctionOn
        | B::FoldFunction
        | B::SumBy
        | B::FoldList
        | B::MapToList
        | B::BitAnd
        | B::BitXor
        | B::IntDiv
        | B::CommonPowerOfTwo
        | B::IsPowerOfTwo
        | B::MapEmpty
        | B::MapInverse
        | B::BagSum => false,
    }
}

fn unranged(model: &Model, ty: &ValueType, constructor: Option<&String>) -> bool {
    let ValueType::Record(owner) = ty else {
        return false;
    };
    let Some(record) = model.records.get(owner) else {
        return false;
    };
    let refinements = match constructor {
        Some(constructor) => record.constructor_refinements.get(constructor),
        None => Some(&record.field_refinements),
    };
    refinements.is_some_and(|refinements| refinements.iter().all(|r| r.is_none()))
}

fn complete_arms(model: &Model, arms: &[(Pattern, ExprId)]) -> bool {
    let patterns = arms.iter().map(|(pattern, _)| pattern).collect::<Vec<_>>();
    if patterns.iter().any(|p| matches!(p, Pattern::Otherwise)) {
        return true;
    }
    if patterns.iter().all(|p| matches!(p, Pattern::Bool(_))) {
        return [true, false].iter().all(|value| {
            patterns
                .iter()
                .any(|p| matches!(p, Pattern::Bool(b) if b == value))
        });
    }
    let mut owners = patterns.iter().map(|p| match p {
        Pattern::Enum { owner, .. } => Some(*owner),
        _ => None,
    });
    let Some(Some(owner)) = owners.next() else {
        return false;
    };
    if !owners.all(|other| other == Some(owner)) {
        return false;
    }
    let Some(variants) = model.definitions.iter().find_map(|d| match &d.kind {
        DefinitionKind::Enum(variants) if d.symbol == owner => Some(variants),
        _ => None,
    }) else {
        return false;
    };
    variants.iter().all(|variant| {
        patterns
            .iter()
            .any(|p| matches!(p, Pattern::Enum { variant: v, .. } if v == variant))
    })
}

fn children(kind: &ExprKind) -> Vec<ExprId> {
    use ExprKind as E;
    match kind {
        E::Literal(_) | E::Name(_) | E::Operator(_) | E::Prime(_) | E::Unreachable(_) => vec![],
        E::Lambda { body, .. } => vec![*body],
        E::After(value) | E::Unary(_, value) | E::Position(value, _) | E::Field(value, _) => {
            vec![*value]
        }
        E::Binary(_, left, right) | E::Index(left, right) => vec![*left, *right],
        E::Call(_, values) | E::Builtin(_, values) | E::Tuple(values) => values.clone(),
        E::Apply(function, values) => std::iter::once(*function)
            .chain(values.iter().copied())
            .collect(),
        E::Record(fields) | E::Message { fields, .. } => {
            fields.iter().map(|(_, value)| *value).collect()
        }
        E::RecordUpdate { source, fields } => std::iter::once(*source)
            .chain(fields.iter().map(|(_, value)| *value))
            .collect(),
        E::MapLiteral(entries) => entries.iter().flat_map(|(k, v)| [*k, *v]).collect(),
        E::MapUpdate {
            source, entries, ..
        } => std::iter::once(*source)
            .chain(entries.iter().flat_map(|(k, v)| [*k, *v]))
            .collect(),
        E::Map { binders, value }
        | E::SetFilter {
            binders,
            predicate: value,
        } => binders
            .iter()
            .map(|(_, domain)| *domain)
            .chain(std::iter::once(*value))
            .collect(),
        E::SetMap {
            binders,
            value,
            predicate,
        } => binders
            .iter()
            .map(|(_, domain)| *domain)
            .chain(std::iter::once(*value))
            .chain(predicate.iter().copied())
            .collect(),
        E::Quant { domain, value, .. } => vec![*domain, *value],
        E::Case { value, arms } => std::iter::once(*value)
            .chain(arms.iter().map(|(_, arm)| *arm))
            .collect(),
    }
}
