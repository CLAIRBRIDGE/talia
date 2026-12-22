use super::*;

impl Encoder<'_> {
    pub(super) fn guarded_domains(&self) -> bool {
        !self.whole_run && !self.old_domains && self.symbolic_binder_depth == 0
    }

    pub(super) fn old_domain(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        let saved = std::mem::replace(&mut self.old_domains, true);
        let items = self.domain(id, depth, environment, active);
        self.old_domains = saved;
        items
    }

    pub(super) fn candidate_limit(&self) -> usize {
        if self.guarded_domains() {
            MAX_EXPANDED_BODY_COPIES
        } else {
            MAX_FINITE_DOMAIN
        }
    }

    pub(super) fn checked_set_element_refinement(
        &self,
        id: ExprId,
        depth: usize,
    ) -> Option<&core::Refinement> {
        let (state, depth) = match self.model.expression(id).kind {
            ExprKind::Name(symbol) => (symbol, depth),
            ExprKind::Prime(symbol) => (symbol, depth + 1),
            ExprKind::After(value) => return self.checked_set_element_refinement(value, depth + 1),
            _ => return None,
        };
        if depth > self.checked_state_depth? || self.state_indices[state.0].is_none() {
            return None;
        }
        let core::Refinement::Set(element) = self.model.refinements.get(&state)? else {
            return None;
        };
        Some(element)
    }
}
