use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_ordered_collections(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Builtin(Builtin::SetToList, arguments) => {
                self.ordered_set_to_list(id, arguments[0], depth, environment, active)?
            }
            ExprKind::Builtin(
                builtin @ (Builtin::SetMax | Builtin::SetMin | Builtin::ListMax | Builtin::ListMin),
                arguments,
            ) => self.ordered_extreme(id, *builtin, arguments[0], depth, environment, active)?,
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
