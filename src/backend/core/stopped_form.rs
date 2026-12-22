use super::*;

#[derive(Debug, Default, PartialEq, Eq)]
pub struct StoppedForm {
    pub always: Vec<(ExprId, bool)>,
    pub rest: bool,
}

impl Model {
    pub fn stopped_form(&self, property: ExprId, normalize: bool) -> StoppedForm {
        let mut form = StoppedForm::default();
        self.stopped_parts(property, normalize, &mut form);
        form
    }

    fn state_level(&self, id: ExprId) -> bool {
        matches!(
            self.expression(id).effect.base,
            Level::Constant | Level::State
        )
    }

    fn is_false(&self, id: ExprId) -> bool {
        matches!(
            self.expression(id).kind,
            ExprKind::Literal(Literal::Bool(false))
        )
    }

    fn stopped_parts(&self, id: ExprId, normalize: bool, form: &mut StoppedForm) {
        match &self.expression(id).kind {
            ExprKind::Name(symbol) => {
                let value = self
                    .definitions
                    .iter()
                    .find(|definition| definition.symbol == *symbol)
                    .and_then(|definition| match &definition.kind {
                        DefinitionKind::Value(value) => Some(*value),
                        _ => None,
                    });
                match value {
                    Some(value) => self.stopped_parts(value, normalize, form),
                    None => form.rest = true,
                }
            }
            ExprKind::Unary(Unary::Always, body) if self.state_level(*body) => {
                form.always.push((*body, true));
            }
            ExprKind::Unary(Unary::Not, inner) if normalize => {
                match &self.expression(*inner).kind {
                    ExprKind::Unary(Unary::Eventually, body) if self.state_level(*body) => {
                        form.always.push((*body, false));
                    }
                    _ => form.rest = true,
                }
            }
            ExprKind::Binary(Binary::And, left, right) => {
                self.stopped_parts(*left, normalize, form);
                self.stopped_parts(*right, normalize, form);
            }
            ExprKind::Binary(Binary::Or, left, right) if normalize && self.is_false(*right) => {
                self.stopped_parts(*left, normalize, form);
            }
            ExprKind::Binary(Binary::Or, left, right) if normalize && self.is_false(*left) => {
                self.stopped_parts(*right, normalize, form);
            }
            ExprKind::Literal(Literal::Bool(true)) => {}
            _ => form.rest = true,
        }
    }
}
