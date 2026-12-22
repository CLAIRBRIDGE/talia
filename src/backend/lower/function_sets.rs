use super::*;

impl Lowering<'_> {
    pub(super) fn boolean_function_set(
        &mut self,
        function: SymbolId,
        parameters: &[SymbolId],
        body: CoreExprId,
    ) -> Option<TlaId> {
        use source::{Binary as O, Builtin as B, ExprKind as E, Literal as L, Pattern as P};
        if self.apalache {
            return None;
        }
        let [keys] = parameters else { return None };
        let contract = self.source.function_contracts.get(&function)?;
        if !contract.recursive || contract.requires.is_some() {
            return None;
        }
        let kind = |id| &self.source.expression(id).kind;
        let named = |id, symbol| matches!(kind(id), E::Name(s) if *s == symbol);
        let E::Builtin(B::SetSize, measure) = kind(contract.decreases?) else {
            return None;
        };
        if !matches!(measure.as_slice(), [argument] if named(*argument, *keys)) {
            return None;
        }
        let E::Case {
            value: condition,
            arms,
        } = kind(body)
        else {
            return None;
        };
        let [
            (P::Bool(true), empty),
            (P::Bool(false) | P::Otherwise, nonempty),
        ] = arms.as_slice()
        else {
            return None;
        };
        let E::Binary(O::Equal, left, right) = kind(*condition) else {
            return None;
        };
        if !named(*left, *keys)
            || !matches!(kind(*right), E::Builtin(B::SetEmpty | B::SetOf, args) if args.is_empty())
        {
            return None;
        }
        let E::Builtin(B::SetOf, singleton) = kind(*empty) else {
            return None;
        };
        let [empty_map] = singleton.as_slice() else {
            return None;
        };
        if !matches!(kind(*empty_map), E::MapLiteral(entries) if entries.is_empty())
            && !matches!(kind(*empty_map), E::Builtin(B::MapEmpty, args) if args.is_empty())
        {
            return None;
        }
        let E::SetMap {
            binders,
            value,
            predicate: None,
        } = kind(*nonempty)
        else {
            return None;
        };
        let [(rest, recursion), (bit, values)] = binders.as_slice() else {
            return None;
        };
        let E::Call(target, arguments) = kind(*recursion) else {
            return None;
        };
        let [remaining] = arguments.as_slice() else {
            return None;
        };
        if *target != function {
            return None;
        }
        let E::Builtin(B::SetDifference, difference) = kind(*remaining) else {
            return None;
        };
        let [domain, removed] = difference.as_slice() else {
            return None;
        };
        if !named(*domain, *keys) {
            return None;
        }
        let E::Builtin(B::SetOf, singleton) = kind(*removed) else {
            return None;
        };
        let [picked] = singleton.as_slice() else {
            return None;
        };
        let E::Builtin(B::SetPick, choice) = kind(*picked) else {
            return None;
        };
        if !matches!(choice.as_slice(), [argument] if named(*argument, *keys)) {
            return None;
        }
        let E::Builtin(B::SetOf, bits) = kind(*values) else {
            return None;
        };
        let [first, second] = bits.as_slice() else {
            return None;
        };
        if !matches!((kind(*first), kind(*second)),
            (E::Literal(L::Bool(a)), E::Literal(L::Bool(b))) if a != b)
        {
            return None;
        }
        let E::Builtin(B::MapInsert, insert) = kind(*value) else {
            return None;
        };
        let [map, key, val] = insert.as_slice() else {
            return None;
        };
        if !named(*map, *rest)
            || !named(*val, *bit)
            || !self.key_proofs.same(self.source, *key, *picked, 24)
        {
            return None;
        }
        let domain = self.name(*keys);
        let range = self.node(tla::Kind::Builtin(tla::Builtin::Boolean));
        let functions = self.node(tla::Kind::FunctionSet { domain, range });
        let size = self.cardinality(domain);
        let zero = self.zero();
        let valid = self.greater_equal(size, zero);
        let empty = self.node(tla::Kind::Set(Vec::new()));
        self.module.recursive.remove(&function);
        let set = self.if_then_else(valid, functions, empty);
        self.note_lowering("boolean-function-set", Some(body), set);
        Some(set)
    }
}
