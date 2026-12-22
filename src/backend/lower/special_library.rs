use super::*;

impl Lowering<'_> {
    pub(super) fn special_library(
        &mut self,
        id: CoreExprId,
        kind: source::ExprKind,
    ) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let result = match kind {
            E::Builtin(
                builtin @ (B::FoldSet
                | B::FoldFunctionOn
                | B::FoldFunction
                | B::SumBy
                | B::FoldList),
                arguments,
            ) => self.fold_builtin(id, builtin, arguments),
            E::Builtin(
                builtin @ (B::MapSumOn
                | B::MapToList
                | B::BitAnd
                | B::BitXor
                | B::IntDiv
                | B::CommonPowerOfTwo
                | B::IsPowerOfTwo
                | B::MapEmpty
                | B::MapInverse
                | B::BagSum),
                arguments,
            ) => self.library_builtin(id, builtin, arguments),
            E::Builtin(
                builtin @ (B::SetToList | B::SetMax | B::SetMin | B::ListMax | B::ListMin),
                arguments,
            ) => self.ordered_collection_builtin(builtin, arguments[0]),
            _ => return None,
        };
        Some(result)
    }
}
