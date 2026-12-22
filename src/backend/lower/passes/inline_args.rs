use super::*;
use std::collections::{BTreeMap, BTreeSet};

const MOST_NODES: usize = 200;

impl Lowering<'_> {
    pub(in crate::backend::lower) fn inline_state_args(
        &mut self,
        function: SymbolId,
        arguments: &[CoreExprId],
        values: &[TlaId],
        call: CoreExprId,
    ) -> Option<TlaId> {
        use source::{ExprKind as E, SymbolKind as K};
        if self.apalache
            || !self.tla_passes.inline_state_args
            || (self.strict_tla && !self.proofs_on())
            || self.source.expression(call).effect.base == source::Level::Temporal
        {
            return None;
        }
        let source = self.source;
        let source::DefinitionKind::Function { parameters, body } = &source
            .definitions
            .iter()
            .find(|definition| definition.symbol == function)?
            .kind
        else {
            return None;
        };
        if parameters.is_empty() || parameters.len() != arguments.len() {
            return None;
        }
        if source
            .function_contracts
            .get(&function)
            .is_some_and(|contract| contract.requires.is_some() || contract.recursive)
        {
            return None;
        }
        if source
            .result_refinements
            .get(&function)
            .is_some_and(|refinement| !refinement.is_none())
        {
            return None;
        }
        for ((argument, value), parameter) in arguments.iter().zip(values).zip(parameters) {
            match source.expression(*argument).kind {
                E::Literal(_) => {}
                E::Name(symbol) => {
                    let kind = source.symbol(symbol).kind;
                    if !matches!(kind, K::State | K::Constant | K::Parameter | K::Derived) {
                        return None;
                    }
                    if !source.total_name(symbol, 4)
                        && !Self::function_reads(source, function, *parameter)
                    {
                        return None;
                    }
                    if source
                        .refinements
                        .get(parameter)
                        .is_some_and(|r| !r.is_none())
                        && !self.total_read(*argument, 8)
                    {
                        return None;
                    }
                }
                _ => return None,
            }
            if !matches!(
                self.module.expressions[value.0].kind,
                tla::Kind::Name(_) | tla::Kind::Literal(_)
            ) {
                return None;
            }
        }
        let root = self.expression(*body);
        let mut seen = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            if seen.insert(id.0) {
                if seen.len() > MOST_NODES {
                    return None;
                }
                let mut kind = self.module.expressions[id.0].kind.clone();
                super::super::sharing::children(&mut kind, |child| pending.push(*child));
            }
        }
        let substitutions = parameters
            .iter()
            .copied()
            .zip(values.iter().copied())
            .collect::<BTreeMap<_, _>>();
        self.module.text_moved = true;
        let mut memo = std::collections::HashMap::new();
        let result = self.substitute_tla(root, &substitutions, &mut memo);
        self.inlined_copies.extend(
            memo.into_iter()
                .filter(|(old, new)| *old != new.0)
                .map(|(old, new)| (TlaId(old), new)),
        );
        self.note_lowering("inline-state-args", Some(call), result);
        Some(result)
    }
}
