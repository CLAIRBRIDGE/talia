use super::*;
use std::sync::Arc;

impl Lowering<'_> {
    pub(super) fn tlc_permutations(&mut self, set: TlaId, element: ValueType) -> TlaId {
        let list_type = ValueType::List(Arc::new(element.clone()));
        let accumulator = self.fresh(list_type.clone());
        let item = self.fresh(element.clone());
        let accumulator_value = self.name(accumulator);
        let item_value = self.name(item);
        let append = self.node(tla::Kind::Builtin(tla::Builtin::Append));
        let body = self.call_node(append, vec![accumulator_value, item_value]);
        let operation = self.node(tla::Kind::Lambda {
            parameters: vec![accumulator, item],
            body,
        });
        let empty = self.empty_collection(&list_type);
        let enumeration =
            self.generated_set_fold(set, operation, empty, element, list_type.clone());
        let elements = self.fresh(list_type);
        let elements_value = self.name(elements);
        let indices = self.domain(elements_value);
        let permutations = self.node(tla::Kind::Builtin(tla::Builtin::Permutations));
        let permutations = self.call_node(permutations, vec![indices]);
        let permutation = self.fresh(ValueType::Map(
            Arc::new(ValueType::Int),
            Arc::new(ValueType::Int),
        ));
        let permutation_value = self.name(permutation);
        let index = self.fresh(ValueType::Int);
        let index_value = self.name(index);
        let permuted_index = self.index(permutation_value, index_value);
        let element = self.index(elements_value, permuted_index);
        let list = self.map(index, indices, element);
        let result = self.node(tla::Kind::SetMap {
            binders: vec![(permutation, permutations)],
            value: list,
            predicate: None,
        });
        self.node(tla::Kind::Let {
            bindings: vec![(elements, enumeration)],
            value: result,
        })
    }
}
