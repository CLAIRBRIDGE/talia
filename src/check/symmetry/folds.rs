use super::flow::binds;
use super::*;
use crate::ast::{Function, Param};
use crate::backend::core::{Builtin, fold_intrinsic, fold_public, library_intrinsic};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Ordered {
    Whole,
    MapKeys,
}

pub(super) struct OrderRead {
    pub index: usize,
    pub part: Ordered,
    pub reader: String,
}

const ORDER_FREE_OPERATORS: &[(&str, &str)] = &[
    ("+", "integer addition is commutative and associative"),
    ("*", "integer multiplication is commutative and associative"),
    ("&&", "conjunction is commutative and associative"),
    ("||", "disjunction is commutative and associative"),
    ("union", "set union is commutative and associative"),
    (
        "intersect",
        "set intersection is commutative and associative",
    ),
];

const ORDER_FREE_CALLS: &[(&str, &str)] = &[
    (
        "min",
        "the smaller of two integers; commutative and associative",
    ),
    (
        "max",
        "the larger of two integers; commutative and associative",
    ),
    ("set.union", "set union is commutative and associative"),
    (
        "set.intersect",
        "set intersection is commutative and associative",
    ),
];

const ORDER_FREE_LIBRARY_FOLDS: &[(&str, &str)] = &[
    (
        "talia__graphs__reachable",
        "the operation does not read its element ({x} - {x} is empty): each step applies \
         the same function to the accumulator, so the result is that function applied \
         once for each element, in any order",
    ),
    (
        "talia__graphs__undirected_closure",
        "the same as reachable: the element is not read",
    ),
    (
        "talia__bags__image",
        "each step adds bag[x] to the count of project(x); additions to a count commute",
    ),
    (
        "talia__dyadic__sum",
        "add is exact addition of reduced dyadic rationals, which is commutative and associative",
    ),
];

fn fold_builtin(name: &str) -> Option<Builtin> {
    fold_public(name).or_else(|| fold_intrinsic(name))
}

fn fold_shape(builtin: Builtin) -> Option<(usize, Ordered, usize, &'static str)> {
    match builtin {
        Builtin::FoldSet => Some((0, Ordered::Whole, 1, "fold_set")),
        Builtin::FoldFunction => Some((0, Ordered::MapKeys, 1, "fold_function")),
        Builtin::FoldFunctionOn => Some((1, Ordered::Whole, 2, "fold_function_on")),
        _ => None,
    }
}

pub(super) fn is_library_order_call(name: &str) -> bool {
    fold_builtin(name).is_some() || library_intrinsic(name) == Some(Builtin::MapInverse)
}

pub(super) fn direct_order_read(
    model: &Checked,
    enclosing: &Decl,
    name: &str,
    arguments: &[Expr],
) -> Option<OrderRead> {
    if is_library_order_call(&enclosing.name)
        || ORDER_FREE_LIBRARY_FOLDS
            .iter()
            .any(|(library, _)| *library == enclosing.name)
    {
        return None;
    }
    if library_intrinsic(name) == Some(Builtin::MapInverse) {
        return Some(OrderRead {
            index: 0,
            part: Ordered::MapKeys,
            reader: "functions.inverse".into(),
        });
    }
    let (index, part, operation, reader) = fold_shape(fold_builtin(name)?)?;
    if arguments
        .get(operation)
        .is_some_and(|operation| order_free_operation(model, enclosing, operation))
    {
        return None;
    }
    Some(OrderRead {
        index,
        part,
        reader: reader.into(),
    })
}

pub(super) fn order_message(set: &SymmetrySet, reader: &str) -> Option<(String, String)> {
    if reader == "functions.inverse" {
        return Some((
            format!(
                "functions.inverse keeps one key for each value, and a permutation of {} can change that key",
                set.name
            ),
            "remove functions.inverse from this expression".into(),
        ));
    }
    matches!(reader, "fold_set" | "fold_function" | "fold_function_on").then(|| {
        (
            format!(
                "{reader} visits the values of {} in an order that a permutation changes, and its operation can depend on that order",
                set.name
            ),
            format!(
                "write the operation as acc + e, acc * e, acc && e, acc || e, acc union e, acc intersect e, min(acc, e) or max(acc, e), where e does not read acc, or use sum_by; or remove {reader} from this expression"
            ),
        )
    })
}

fn order_free_operation(model: &Checked, enclosing: &Decl, operation: &Expr) -> bool {
    match &operation.kind {
        ExprKind::Parenthesized(inner) => order_free_operation(model, enclosing, inner),
        ExprKind::Lambda(parameters, _, body) => {
            parameters.len() == 2 && accumulates(model, &parameters[0].name, body)
        }
        ExprKind::Name(name) if !binds(enclosing, name) => {
            let Some(function) =
                model
                    .declarations
                    .iter()
                    .find_map(|declaration| match &declaration.kind {
                        DeclKind::Fn(function) if declaration.name == *name => Some(function),
                        _ => None,
                    })
            else {
                return false;
            };
            let [accumulator, _] = function.parameters.as_slice() else {
                return false;
            };
            let free = |value: &Option<Expr>| {
                value
                    .as_ref()
                    .is_none_or(|value| !mentions(value, &accumulator.name))
            };
            (free(&function.requires)
                && free(&function.decreases)
                && accumulates(model, &accumulator.name, &function.body))
                || flat_join(model, function)
        }
        _ => false,
    }
}

fn accumulates(model: &Checked, accumulator: &str, body: &Block) -> bool {
    body.bindings
        .iter()
        .all(|(name, value)| name != accumulator && !mentions(value, accumulator))
        && order_free_step(model, accumulator, &body.value)
}

fn order_free_step(model: &Checked, accumulator: &str, value: &Expr) -> bool {
    let (left, right) = match &value.kind {
        ExprKind::Parenthesized(inner) => return order_free_step(model, accumulator, inner),
        ExprKind::Binary(operator, left, right)
            if ORDER_FREE_OPERATORS
                .iter()
                .any(|(name, _)| *name == operator.as_str())
                && (!matches!(operator.as_str(), "+" | "*")
                    || model
                        .source_type(value)
                        .is_some_and(|ty| matches!(model.types.get(ty), Type::Int))) =>
        {
            (left.as_ref(), right.as_ref())
        }
        ExprKind::Call(callee, arguments)
            if arguments.len() == 2
                && !model.authored_call(value)
                && model
                    .resolved_builtin(value)
                    .map(str::to_string)
                    .or_else(|| super::call_name(callee))
                    .is_some_and(|name| ORDER_FREE_CALLS.iter().any(|(call, _)| *call == name)) =>
        {
            (&arguments[0], &arguments[1])
        }
        _ => return false,
    };
    (is_name(left, accumulator) && !mentions(right, accumulator))
        || (is_name(right, accumulator) && !mentions(left, accumulator))
}

fn flat_join(model: &Checked, function: &Function) -> bool {
    let [Param { name: a, .. }, Param { name: b, .. }] = function.parameters.as_slice() else {
        return false;
    };
    let Some(requires) = &function.requires else {
        return false;
    };
    if !function.body.bindings.is_empty() || function.decreases.is_some() {
        return false;
    }
    let ExprKind::Case(condition, arms) = &strip(&function.body.value).kind else {
        return false;
    };
    let [
        (Pattern::Name(yes_pattern), yes),
        (Pattern::Name(no_pattern), no),
    ] = arms.as_slice()
    else {
        return false;
    };
    if yes_pattern != "True"
        || no_pattern != "_"
        || !yes.bindings.is_empty()
        || !no.bindings.is_empty()
    {
        return false;
    }
    let tested = if is_name(&yes.value, b) && is_name(&no.value, a) {
        a
    } else if is_name(&yes.value, a) && is_name(&no.value, b) {
        b
    } else {
        return false;
    };
    let Some(constant) = equality_with_constant(model, condition, tested) else {
        return false;
    };
    let mut terms = Vec::new();
    disjuncts(requires, &mut terms);
    let [first, second, third] = terms.as_slice() else {
        return false;
    };
    let mut seen = [false; 3];
    for term in [first, second, third] {
        if equality_with_constant(model, term, a).as_deref() == Some(constant.as_str()) {
            seen[0] = true;
        } else if equality_with_constant(model, term, b).as_deref() == Some(constant.as_str()) {
            seen[1] = true;
        } else if equal_names(term, a, b) {
            seen[2] = true;
        }
    }
    seen == [true; 3]
}

fn disjuncts<'a>(expression: &'a Expr, output: &mut Vec<&'a Expr>) {
    match &strip(expression).kind {
        ExprKind::Binary(operator, left, right) if operator == "||" => {
            disjuncts(left, output);
            disjuncts(right, output);
        }
        _ => output.push(strip(expression)),
    }
}

fn equality_with_constant(model: &Checked, expression: &Expr, name: &str) -> Option<String> {
    let ExprKind::Binary(operator, left, right) = &strip(expression).kind else {
        return None;
    };
    if operator != "==" {
        return None;
    }
    let constant = |value: &Expr| match &strip(value).kind {
        ExprKind::Name(constant)
            if model
                .constructors
                .get(constant)
                .is_some_and(|owner| model.enums.contains_key(owner)) =>
        {
            Some(constant.clone())
        }
        _ => None,
    };
    if is_name(left, name) {
        constant(right)
    } else if is_name(right, name) {
        constant(left)
    } else {
        None
    }
}

fn equal_names(expression: &Expr, a: &str, b: &str) -> bool {
    matches!(&strip(expression).kind, ExprKind::Binary(operator, left, right)
        if operator == "=="
            && ((is_name(left, a) && is_name(right, b)) || (is_name(left, b) && is_name(right, a))))
}

fn strip(expression: &Expr) -> &Expr {
    match &expression.kind {
        ExprKind::Parenthesized(inner) => strip(inner),
        _ => expression,
    }
}

fn is_name(expression: &Expr, name: &str) -> bool {
    matches!(&strip(expression).kind, ExprKind::Name(found) if found == name)
}

fn mentions(expression: &Expr, name: &str) -> bool {
    let mut found = false;
    visit_expr(expression, &mut |expression| {
        found |= matches!(&expression.kind, ExprKind::Name(used) | ExprKind::Prime(used) if used == name);
    });
    found
}
