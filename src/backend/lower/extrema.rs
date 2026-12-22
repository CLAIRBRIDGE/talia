use super::*;
use std::sync::Arc;

impl Lowering<'_> {
    pub(super) fn tlc_set_extremum(
        &mut self,
        collection: TlaId,
        element: ValueType,
        less: TlaId,
        maximum: bool,
    ) -> TlaId {
        let supplied = collection;
        let values = self.fresh(ValueType::Set(Arc::new(element.clone())));
        let collection = self.name(values);
        let candidate = self.fresh(element.clone());
        let other = self.fresh(element.clone());
        let candidate_value = self.name(candidate);
        let other_value = self.name(other);
        let more_extreme = if maximum {
            self.call_node(less, vec![candidate_value, other_value])
        } else {
            self.call_node(less, vec![other_value, candidate_value])
        };
        let no_more_extreme = self.not(more_extreme);
        let predicate = self.node(tla::Kind::Quant {
            universal: true,
            binder: other,
            domain: collection,
            value: no_more_extreme,
        });
        let chosen = self.node(tla::Kind::Choose {
            binder: candidate,
            domain: collection,
            predicate,
        });
        let empty = self.node(tla::Kind::Set(Vec::new()));
        let nonempty = self.not_equal(collection, empty);
        let message = self.message(if maximum {
            "set.max requires a non-empty set"
        } else {
            "set.min requires a non-empty set"
        });
        let assertion = self.assertion(nonempty, message);
        let fallback = self.default_value(&element);
        let body = self.if_then_else(assertion, chosen, fallback);
        let name = self.special(
            &format!("TaliaExtremum_{}", self.module.symbols.len()),
            None,
        );
        let operator = self.name(name);
        let value = self.call_node(operator, vec![supplied]);
        self.node(tla::Kind::LetOperator {
            name,
            parameters: vec![values],
            body,
            value,
        })
    }
}
