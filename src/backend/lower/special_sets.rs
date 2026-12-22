use super::*;

impl Lowering<'_> {
    pub(super) fn special_sets(&mut self, id: CoreExprId, kind: source::ExprKind) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let result = match kind {
            E::SetFilter { binders, predicate } => {
                let source_domain = binders[0].1;
                let body = predicate;
                let binders = binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, self.expression(domain)))
                    .collect::<Vec<_>>();
                let predicate = self.expression(predicate);
                if let [(binder, domain)] = binders.as_slice() {
                    let filter = self.node(tla::Kind::SetFilter {
                        binder: *binder,
                        domain: *domain,
                        predicate,
                    });
                    self.force_lazy(id, filter, &[source_domain], body)
                } else {
                    let values = binders
                        .iter()
                        .map(|(binder, _)| self.name(*binder))
                        .collect();
                    let ty = match self.source.expression(id).ty.clone() {
                        ValueType::Set(element) => element.as_ref().clone(),
                        _ => unreachable!("checked set filter type"),
                    };
                    let value = self.typed_tuple(values, &ty);
                    self.node(tla::Kind::SetMap {
                        binders,
                        value,
                        predicate: Some(predicate),
                    })
                }
            }
            E::SetMap {
                binders,
                value,
                predicate,
            } => {
                let binders = binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, self.expression(domain)))
                    .collect();
                let value = self.expression(value);
                let predicate = predicate.map(|predicate| self.expression(predicate));
                self.set_image(binders, value, predicate)
            }
            E::Builtin(B::ChoiceGuard, arguments) => {
                if !self.source.constant_domain(arguments[0]) {
                    self.truth()
                } else {
                    let set = self.expression(arguments[0]);
                    let empty = self.node(tla::Kind::Set(Vec::new()));
                    let condition = self.not_equal(set, empty);
                    let message = self.message("choose has no candidates (empty choice)");
                    self.assertion(condition, message)
                }
            }
            E::Builtin(B::SetEmpty | B::SetOf, arguments) if arguments.is_empty() => {
                let ty = self.source.expression(id).ty.clone();
                return Some(self.empty_collection(&ty));
            }
            _ => return None,
        };
        Some(result)
    }
}
