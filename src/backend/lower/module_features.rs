use super::*;

#[path = "power_refusal.rs"]
mod power_refusal;

pub(super) fn features(source: &source::Model, apalache: bool) -> ast::Result<(bool, bool)> {
    let reachable = apalache.then(|| source.reachable_code());
    if apalache
        && let Some((reachable, _)) = &reachable
        && let Some(pick) = source
            .expressions
            .iter()
            .enumerate()
            .find_map(|(index, expression)| {
                (reachable.contains(&source::ExprId(index))
                    && matches!(
                        expression.kind,
                        source::ExprKind::Builtin(source::Builtin::SetPick, _)
                    ))
                .then_some(expression)
            })
    {
        return Err(pick
            .origin
            .error("pick is not supported on the Apalache engine yet"));
    }
    if let Some((expressions, actions)) = &reachable
        && let Some(power) = power_refusal::non_constant_power(source, expressions, actions)
    {
        return Err(power.origin.error(
            "power with a non-constant exponent is not supported on the Apalache engine yet",
        ));
    }
    if apalache
        && let Some((reachable, _)) = &reachable
        && let Some(bounded) =
            source
                .expressions
                .iter()
                .enumerate()
                .find_map(|(index, expression)| {
                    let source::ExprKind::Builtin(source::Builtin::ListBounded, arguments) =
                        &expression.kind
                    else {
                        return None;
                    };
                    (reachable.contains(&source::ExprId(index))
                        && source.expression(arguments[1]).effect.base != source::Level::Constant)
                        .then_some(expression)
                })
    {
        return Err(bounded
            .origin
            .error("list.bounded length must be constant on the Apalache engine"));
    }
    fn contains_list(
        model: &source::Model,
        ty: &ValueType,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
    ) -> bool {
        contains_list_memo(model, ty, visiting, &mut std::collections::BTreeMap::new())
    }

    fn contains_list_memo(
        model: &source::Model,
        ty: &ValueType,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
        memo: &mut std::collections::BTreeMap<
            (ValueType, std::collections::BTreeSet<SymbolId>),
            bool,
        >,
    ) -> bool {
        let key = (ty.clone(), visiting.clone());
        if let Some(value) = memo.get(&key) {
            return *value;
        }
        let result = match ty {
            ValueType::List(_) => true,
            ValueType::Set(value) => contains_list_memo(model, value, visiting, memo),
            ValueType::Map(key, value) => {
                contains_list_memo(model, key, visiting, memo)
                    || contains_list_memo(model, value, visiting, memo)
            }
            ValueType::Tuple(values) => values
                .iter()
                .any(|value| contains_list_memo(model, value, visiting, memo)),
            ValueType::Record(owner) if visiting.insert(*owner) => {
                let found = model.records[owner]
                    .constructors
                    .values()
                    .flatten()
                    .any(|(_, field)| contains_list_memo(model, field, visiting, memo));
                visiting.remove(owner);
                found
            }
            _ => false,
        };
        memo.insert(key, result);
        result
    }
    let uses_sequences = source
        .symbols
        .iter()
        .filter_map(|symbol| symbol.ty.as_ref())
        .chain(source.expressions.iter().map(|expression| &expression.ty))
        .any(|ty| contains_list(source, ty, &mut std::collections::BTreeSet::new()))
        || source.expressions.iter().any(|expression| {
            matches!(
                expression.kind,
                source::ExprKind::Builtin(
                    source::Builtin::BitAnd
                        | source::Builtin::BitXor
                        | source::Builtin::CommonPowerOfTwo,
                    _
                )
            )
        });
    let uses_folds = source.expressions.iter().any(|expression| {
        matches!(
            expression.kind,
            source::ExprKind::Builtin(
                source::Builtin::MapSumOn
                    | source::Builtin::FoldSet
                    | source::Builtin::FoldFunctionOn
                    | source::Builtin::FoldFunction
                    | source::Builtin::SumBy
                    | source::Builtin::FoldList
                    | source::Builtin::MapInverse
                    | source::Builtin::BagSum
                    | source::Builtin::BitAnd
                    | source::Builtin::BitXor
                    | source::Builtin::CommonPowerOfTwo
                    | source::Builtin::SetToList
                    | source::Builtin::SetMax
                    | source::Builtin::SetMin
                    | source::Builtin::ListMax
                    | source::Builtin::ListMin
                    | source::Builtin::ListMap
                    | source::Builtin::ListLongestCommonPrefix
                    | source::Builtin::ListIndexOf
                    | source::Builtin::ListLexLeq
                    | source::Builtin::ListPermutations
                    | source::Builtin::ListBounded,
                _
            )
        )
    });
    Ok((uses_sequences, uses_folds))
}

pub(super) fn symmetric_constants(
    c: &mut Lowering<'_>,
    checked: &Checked,
    supplied_symmetric_values: Option<&std::collections::BTreeMap<(String, String), String>>,
) {
    let source = c.source;
    let owned_symmetric_values;
    let symmetric_values = if let Some(values) = supplied_symmetric_values {
        values
    } else {
        owned_symmetric_values = symmetry_value_names(checked);
        &owned_symmetric_values
    };
    for ((enum_name, constructor), name) in symmetric_values {
        let Some(owner) = source
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == enum_name.as_str())
            .map(SymbolId)
        else {
            continue;
        };
        let Some(source::DefinitionKind::Enum(constructors)) = source
            .definitions
            .iter()
            .find(|definition| definition.symbol == owner)
            .map(|definition| &definition.kind)
        else {
            continue;
        };
        if !constructors.contains(constructor) {
            continue;
        }
        c.origin = source.symbol(owner).origin.clone();
        let symbol = c.special(name, Some(ValueType::Enum(owner)));
        c.module.constants.push(symbol);
        c.symmetric_values
            .insert((owner, constructor.clone()), symbol);
    }
}
