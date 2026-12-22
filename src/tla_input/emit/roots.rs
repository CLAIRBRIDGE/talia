use super::super::super::scope::Global;
use super::super::{Emitter, R};
use super::Parts;

impl<'m> Emitter<'m> {
    fn root_list(&self, parts: &Parts<'m>) -> R<super::super::super::sumty::Roots<'m>> {
        let mut heads = vec![parts.init, parts.next];
        heads.extend(parts.fair_roots.iter().copied());
        let cfg = &self.model.cfg;
        let names = cfg
            .invariants
            .iter()
            .chain(&cfg.properties)
            .chain(&cfg.constraints)
            .chain(&cfg.action_constraints)
            .chain(cfg.view.iter());
        let names = names.cloned().collect();
        let computed = self.model.computed.iter().map(|(_, e)| e);
        let tail = computed
            .chain(self.model.assumes.iter().map(|(_, e)| e))
            .collect();
        Ok(super::super::super::sumty::Roots {
            init: Some(parts.init),
            heads,
            names,
            tail,
        })
    }

    pub(in super::super) fn infer_roots(&mut self, parts: &Parts<'m>) -> R<()> {
        let roots = self.root_list(parts)?;
        if super::super::super::sumty::declares_sum(self.model) {
            let plan = super::super::super::sumty::plan(self.model, &roots)?;
            self.inf.install_plan(plan)?;
        }
        for root in &roots.heads {
            self.inf.expr(root)?;
        }
        for (name, at) in &roots.names {
            self.def0(name, at)?;
            if let Global::Def(def) = self.model.global(name, at)? {
                self.inf.def_ty(def)?;
            }
        }
        for root in &roots.tail {
            self.inf.expr(root)?;
        }
        Ok(())
    }
}
