use super::*;
use std::collections::BTreeSet;

impl Lowering<'_> {
    pub(super) fn set_image(
        &mut self,
        binders: Vec<(SymbolId, TlaId)>,
        value: TlaId,
        predicate: Option<TlaId>,
    ) -> TlaId {
        if self.apalache || binders.len() < 2 || predicate.is_some() {
            return self.node(tla::Kind::SetMap {
                binders,
                value,
                predicate,
            });
        }
        let mut earlier = BTreeSet::new();
        let independent = binders.iter().all(|(binder, domain)| {
            let mut referenced = BTreeSet::new();
            self.runtime_symbols_in(*domain, &mut referenced, &mut BTreeSet::new());
            let independent = referenced.is_disjoint(&earlier);
            earlier.insert(*binder);
            independent
        });
        if !independent {
            return self.node(tla::Kind::SetMap {
                binders,
                value,
                predicate,
            });
        }
        let mut image = self.node(tla::Kind::SetMapCartesian {
            binders: binders.clone(),
            value,
        });
        let empty = self.node(tla::Kind::Set(Vec::new()));
        for (_, domain) in binders[..binders.len() - 1].iter().rev() {
            let is_empty = self.equal(*domain, empty);
            image = self.if_then_else(is_empty, empty, image);
        }
        image
    }
}
