use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

impl Lowering<'_> {
    pub(super) fn map_from_keys(
        &mut self,
        id: CoreExprId,
        binders: Vec<(SymbolId, TlaId)>,
        value: TlaId,
    ) -> TlaId {
        let mut earlier = BTreeSet::new();
        let mut dependent = false;
        for (binder, domain) in &binders {
            let mut read = BTreeSet::new();
            self.runtime_symbols_in(*domain, &mut read, &mut BTreeSet::new());
            dependent |= !read.is_disjoint(&earlier);
            earlier.insert(*binder);
        }
        if !dependent {
            return self.node(tla::Kind::Map { binders, value });
        }
        let ValueType::Map(key_type, _) = self.source.expression(id).ty.clone() else {
            unreachable!("checked map comprehension type")
        };
        let key = self.fresh(key_type.as_ref().clone());
        let mut bindings = Vec::with_capacity(binders.len());
        for (index, (binder, _)) in binders.iter().enumerate() {
            let tuple = self.name(key);
            let position = self.node(tla::Kind::Literal(tla::Literal::Int(
                (index + 1).to_string(),
            )));
            bindings.push((*binder, self.node(tla::Kind::Index(tuple, position))));
        }
        let value = self.node(tla::Kind::Let { bindings, value });
        let names = binders
            .iter()
            .map(|(binder, _)| self.name(*binder))
            .collect();
        let tuple = self.node(tla::Kind::Tuple(names));
        let fresh = binders
            .iter()
            .map(|(binder, _)| (*binder, self.runtime_fresh_copy(*binder)))
            .collect::<BTreeMap<_, _>>();
        let keys = self.node(tla::Kind::SetMap {
            binders,
            value: tuple,
            predicate: None,
        });
        let keys = self.runtime_renamed(keys, &fresh, &BTreeMap::new(), &mut HashMap::new());
        if !self.apalache {
            return self.node(tla::Kind::Map {
                binders: vec![(key, keys)],
                value,
            });
        }
        let name = self.special(
            &format!("TaliaMapKeys_{}", self.module.symbols.len()),
            Some(ValueType::Set(key_type)),
        );
        let domain = self.name(name);
        let map = self.node(tla::Kind::Map {
            binders: vec![(key, domain)],
            value,
        });
        self.node(tla::Kind::LetOperator {
            name,
            parameters: Vec::new(),
            body: keys,
            value: map,
        })
    }
}
