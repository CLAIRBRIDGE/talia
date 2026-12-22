use super::*;

mod scope;
use scope::{
    PrimeScope, bind_pattern, first_varying_accessor, prime_root, root_span, varies_with_step,
};
mod render;
use render::{fresh_let_name, list_reads, render};
mod call_arguments;
use call_arguments::{normalize_explicit_call_primes, strip_call_argument_primes};
mod ambiguity;
use ambiguity::ambiguous_prime;
mod reads;
use reads::prime_written_reads;
mod written;
use written::prime_written_expression;
mod expression;
use expression::expression_inner;

#[cfg(test)]
mod tests;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PrimeRewrite {
    pub span: Span,
    pub insertions: Vec<usize>,
    pub value_end: usize,
    pub remove_trailing: bool,
    pub canonical: String,
    pub message: String,
}

pub(crate) fn canonicalize_property_primes(declarations: &mut [Decl]) -> Result<Vec<PrimeRewrite>> {
    let top_level_names = declarations
        .iter()
        .map(|declaration| declaration.name.clone())
        .collect::<BTreeSet<_>>();
    let stateful = declarations
        .iter()
        .filter(|declaration| {
            matches!(
                declaration.kind,
                DeclKind::State { .. } | DeclKind::Derived(_)
            )
        })
        .map(|declaration| declaration.name.clone())
        .collect::<BTreeSet<_>>();
    let functions = declarations
        .iter()
        .filter(|declaration| matches!(declaration.kind, DeclKind::Fn(_)))
        .map(|declaration| declaration.name.clone())
        .collect::<BTreeSet<_>>();
    let mut reverse = BTreeMap::<String, Vec<String>>::new();
    for declaration in declarations.iter().filter(|d| functions.contains(&d.name)) {
        for name in references(declaration) {
            reverse
                .entry(name)
                .or_default()
                .push(declaration.name.clone());
        }
    }
    let mut state_reading_functions = BTreeSet::new();
    let mut pending = std::collections::VecDeque::from_iter(stateful.iter().cloned());
    while let Some(name) = pending.pop_front() {
        for dependent in reverse.get(&name).into_iter().flatten() {
            if state_reading_functions.insert(dependent.clone()) {
                pending.push_back(dependent.clone());
            }
        }
    }
    let mut rewrites = Vec::new();

    let scope = ScopeMap::new();
    for declaration in declarations {
        if declaration.name.contains("__talia_refinement_") {
            continue;
        }
        if let DeclKind::Property(_, body) = &mut declaration.kind {
            block(
                body,
                &top_level_names,
                &stateful,
                &functions,
                &state_reading_functions,
                &scope,
                &mut rewrites,
            )?;
        }
    }
    Ok(rewrites)
}

fn block(
    block: &mut Block,
    top_level_names: &BTreeSet<String>,
    stateful: &BTreeSet<String>,
    functions: &BTreeSet<String>,
    state_reading_functions: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
    output: &mut Vec<PrimeRewrite>,
) -> Result<()> {
    let mut inner = scope.clone();
    for (name, value) in &mut block.bindings {
        expression(
            value,
            top_level_names,
            stateful,
            functions,
            state_reading_functions,
            &inner,
            output,
        )?;
        inner.insert(name.clone(), PrimeScope::Let(Box::new(value.clone())));
    }
    expression(
        &mut block.value,
        top_level_names,
        stateful,
        functions,
        state_reading_functions,
        &inner,
        output,
    )
}

mod after_expression;

fn expression(
    value: &mut Expr,
    top_level_names: &BTreeSet<String>,
    stateful: &BTreeSet<String>,
    functions: &BTreeSet<String>,
    state_reading_functions: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
    output: &mut Vec<PrimeRewrite>,
) -> Result<()> {
    crate::stack::maybe_grow(|| {
        expression_inner(
            value,
            top_level_names,
            stateful,
            functions,
            state_reading_functions,
            scope,
            output,
        )
    })
}
