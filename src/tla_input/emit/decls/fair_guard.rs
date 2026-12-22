use super::super::super::Refusal;
use super::super::super::ast::Kind;
use super::super::prop_fair::premise::Why;
use super::super::props::Parts;
use super::super::{Emitter, R};

impl<'m> Emitter<'m> {
    pub(super) fn guarded_fairness(&mut self, parts: &Parts<'m>) -> R<()> {
        for (binders, fair) in &parts.fairness {
            let Kind::Fair(_, _, action) = &fair.kind else {
                continue;
            };
            let Kind::Name(name, args) = &action.kind else {
                continue;
            };
            if args.iter().any(|arg| self.level_of(arg) > 0) {
                continue;
            }
            let Some(def) = self.model.def_named(name) else {
                continue;
            };
            if !self.invoked.contains_key(&def.name) || self.fair_call_in_next(binders, action) {
                continue;
            }
            if fair
                .enabled_instance
                .as_ref()
                .is_some_and(|origin| origin.chain.is_empty())
            {
                self.move_fair(binders, fair, Why::Whole);
                continue;
            }
            return Err(Refusal::unsupported(
                action.at.clone(),
                &format!(
                    "fairness on {name}, which the next-state relation calls only behind a condition that is not part of {name} (TLC's ENABLED is of {name} alone; Talia's fair is of the step's {name} transitions)"
                ),
            ));
        }
        Ok(())
    }
}
