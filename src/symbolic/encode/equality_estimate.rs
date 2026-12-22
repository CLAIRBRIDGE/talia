use super::equality::Form;
use super::*;

struct Discard;

impl Solver for Discard {
    fn raw(&mut self, _: &str) -> Result<(), String> {
        Ok(())
    }

    fn declare_sort(&mut self, _: &str, _: usize) -> Result<(), String> {
        Ok(())
    }

    fn declare_const(&mut self, _: &str, _: &str) -> Result<(), String> {
        Ok(())
    }

    fn declare_fun(&mut self, _: &str, _: &[&str], _: &str) -> Result<(), String> {
        Ok(())
    }

    fn assert(&mut self, _: &str) -> Result<(), String> {
        Ok(())
    }

    fn check_sat(&mut self) -> Result<Sat, String> {
        Err("the estimate of map equalities asks no question".into())
    }

    fn get_model(&mut self) -> Result<String, String> {
        Err("the estimate of map equalities has no model".into())
    }

    fn get_values(&mut self, _: &[String]) -> Result<Vec<(String, String)>, String> {
        Err("the estimate of map equalities has no values".into())
    }

    fn push(&mut self) -> Result<(), String> {
        Ok(())
    }

    fn pop(&mut self) -> Result<(), String> {
        Ok(())
    }
}

type Pass<'p, E> = Box<dyn FnOnce(&mut E, &mut dyn Solver) -> Result<(), String> + 'p>;

impl<'a> Encoder<'a> {
    pub(super) fn choose_equality_form(
        &mut self,
        depths: usize,
        base: Pass<'_, Self>,
        depth: Pass<'_, Self>,
        frame: Pass<'_, Self>,
    ) {
        let estimate = self
            .clone()
            .estimate_equalities(depths, base, depth, frame)
            .ok()
            .flatten();
        self.equality_budget.choose(estimate);
    }

    pub(super) fn compare_frames(&mut self) -> Result<(), String> {
        for state in self.model.states.clone() {
            self.state_equal(state, &state_name(state, 1), &state_name(state, 0))?;
        }
        Ok(())
    }

    fn estimate_equalities(
        mut self,
        depths: usize,
        base: Pass<'_, Self>,
        depth: Pass<'_, Self>,
        frame: Pass<'_, Self>,
    ) -> Result<Option<(usize, usize)>, String> {
        self.equality_budget = Default::default();
        self.equality_budget.set_form(Form::All);
        let mut solver = Discard;
        crate::memory::symbolic_growth_for_test("estimate");
        self.declare_prelude(&mut solver)?;
        base(&mut self, &mut solver)?;
        self.declare_pending(&mut solver)?;
        let (base_copies, base_stores, _) = self.equality_budget.counts();
        depth(&mut self, &mut solver)?;
        self.declare_pending(&mut solver)?;
        let (depth_copies, depth_stores, _) = self.equality_budget.counts();
        frame(&mut self, &mut solver)?;
        self.declare_pending(&mut solver)?;
        let (copies, stores, finite_kept) = self.equality_budget.counts();
        if finite_kept > 0 {
            return Ok(None);
        }
        let frames = depths.saturating_mul(depths + 1) / 2;
        Ok(Some((
            base_copies
                .saturating_add(depths.saturating_mul(depth_copies - base_copies))
                .saturating_add(frames.saturating_mul(copies - depth_copies)),
            base_stores
                .saturating_add(depths.saturating_mul(depth_stores - base_stores))
                .saturating_add(frames.saturating_mul(stores - depth_stores)),
        )))
    }
}
