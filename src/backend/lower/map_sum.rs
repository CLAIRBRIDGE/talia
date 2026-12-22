use super::*;

impl Lowering<'_> {
    pub(super) fn apalache_map_sum(
        &mut self,
        source: CoreExprId,
        map: TlaId,
        keys: TlaId,
    ) -> TlaId {
        let ValueType::Map(key_type, _) = self.source.expression(source).ty.clone() else {
            unreachable!("typed map sum")
        };
        let accumulator = self.fresh(ValueType::Int);
        let key = self.fresh(key_type.as_ref().clone());
        let acc = self.name(accumulator);
        let key_value = self.name(key);
        let entry = self.index(map, key_value);
        let body = self.add(acc, entry);
        let operation = self.node(tla::Kind::Lambda {
            parameters: vec![accumulator, key],
            body,
        });
        let zero = self.zero();
        let sum = self.apalache_fold(
            tla::Builtin::ApaFoldSet,
            operation,
            zero,
            keys,
            ValueType::Int,
        );
        let domain = self.domain(map);
        let present = self.contains(key_value, domain);
        let valid = self.node(tla::Kind::Quant {
            universal: true,
            binder: key,
            domain: keys,
            value: present,
        });
        let message = self.lookup_message();
        let assertion = self.assertion(valid, message);
        self.if_then_else(assertion, sum, zero)
    }
}
