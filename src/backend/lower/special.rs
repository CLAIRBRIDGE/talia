use super::*;

impl Lowering<'_> {
    pub(super) fn special_expression(&mut self, id: CoreExprId) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let kind = self.source.expression(id).kind.clone();
        match &kind {
            E::Binary(..) => self.special_numbers(kind),
            E::Prime(..) | E::Unary(..) | E::After(..) => self.special_temporal(kind),
            E::Quant { .. } => self
                .type_membership(id)
                .or_else(|| self.split_mixed_universal(&kind))
                .or_else(|| self.special_functions(id, kind)),
            E::Operator(..) | E::Lambda { .. } | E::Apply(..) | E::Call(..) => {
                self.special_functions(id, kind)
            }
            E::Index(..) | E::Map { .. } | E::MapLiteral(..) | E::MapUpdate { .. } => {
                self.special_maps(id, kind)
            }
            E::SetFilter { .. } | E::SetMap { .. } => self.special_sets(id, kind),
            E::Tuple(..)
            | E::Position(..)
            | E::Case { .. }
            | E::Field(..)
            | E::Record(..)
            | E::Message { .. }
            | E::RecordUpdate { .. } => self.special_records(id, kind),
            E::Builtin(builtin, _) => match builtin {
                B::Div | B::Mod | B::Pow => self.special_numbers(kind),
                B::MapContains | B::MapSize => self.special_maps(id, kind),
                B::ChoiceGuard | B::SetEmpty | B::SetOf => self.special_sets(id, kind),
                B::FoldSet
                | B::FoldFunctionOn
                | B::FoldFunction
                | B::SumBy
                | B::FoldList
                | B::MapSumOn
                | B::MapToList
                | B::BitAnd
                | B::BitXor
                | B::IntDiv
                | B::CommonPowerOfTwo
                | B::IsPowerOfTwo
                | B::MapEmpty
                | B::MapInverse
                | B::BagSum
                | B::SetToList
                | B::SetMax
                | B::SetMin
                | B::ListMax
                | B::ListMin => self.special_library(id, kind),
                B::ListEmpty
                | B::ListOf
                | B::ListAppend
                | B::ListConcat
                | B::ListFirst
                | B::ListRest
                | B::ListLength
                | B::ListIsEmpty
                | B::ListContains
                | B::ListIndex
                | B::ListSlice => self.special_lists(id, kind),
                B::ListFilter
                | B::ListMap
                | B::ListRemoveAt
                | B::ListRemoveAll
                | B::ListToSet
                | B::ListIndexOf => self.special_list_transforms(id, kind),
                B::ListIsPrefix
                | B::ListIsStrictPrefix
                | B::ListLongestCommonPrefix
                | B::ListRotate
                | B::ListRotations
                | B::ListLexLeq => self.special_list_order(kind),
                B::ListPermutations | B::ListBounded => self.special_list_domains(kind),
                _ => None,
            },
            E::Unreachable(text) => Some(self.unreachable_value(id, text)),
            _ => None,
        }
    }

    fn unreachable_value(&mut self, id: CoreExprId, text: &str) -> TlaId {
        let ty = self.source.expression(id).ty.clone();
        let never = self.falsehood();
        let message = self.message(&format!("reached unreachable: {text}"));
        let checked = self.assertion(never, message);
        let value = if self.apalache || ty.complete() {
            self.default_value(&ty)
        } else {
            self.falsehood()
        };
        self.if_then_else(checked, value, value)
    }
}
