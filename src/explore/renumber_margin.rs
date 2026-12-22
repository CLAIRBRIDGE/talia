use super::renumber::LevelKeys;
use super::*;

impl LevelKeys {
    pub(super) fn note_width(&self, start: usize, count: usize) {
        let before = match self.widths[0].load(Ordering::Relaxed) {
            0 => start,
            last => last,
        };
        self.widths[1].store(before, Ordering::Relaxed);
        self.widths[0].store(count, Ordering::Relaxed);
    }

    pub(super) fn expected_level(&self) -> usize {
        let (last, before) = (
            self.widths[0].load(Ordering::Relaxed),
            self.widths[1].load(Ordering::Relaxed),
        );
        let growth = if before == 0 {
            1.0
        } else {
            (last as f64 / before as f64).max(1.0)
        };
        (last as f64 * growth).ceil() as usize
    }

    pub(super) fn join_bytes_per_state() -> usize {
        2 * std::mem::size_of::<u64>()
            + 2 * std::mem::size_of::<u32>()
            + std::mem::size_of::<LevelEntry<'static>>()
            + std::mem::size_of::<PendingState>()
    }

    pub(super) fn margin(&self, states: usize, estimate: usize, resident: Option<u64>) -> usize {
        if let Some(resident) = resident
            && states > self.sample_states.load(Ordering::Relaxed)
        {
            let (before_states, before_resident) = (
                self.sample_states.load(Ordering::Relaxed),
                self.sample_resident.load(Ordering::Relaxed),
            );
            if before_states > 0 && resident > before_resident {
                let grown = (resident - before_resident) / (states - before_states) as u64;
                self.growth.store(grown as usize, Ordering::Relaxed);
            }
            self.sample_states.store(states, Ordering::Relaxed);
            self.sample_resident.store(resident, Ordering::Relaxed);
        }
        let (growth, join, level) = self.margin_parts(states, estimate);
        (growth + join).saturating_mul(level)
    }

    pub(super) fn margin_parts(&self, states: usize, estimate: usize) -> (usize, usize, usize) {
        let growth = match self.growth.load(Ordering::Relaxed) {
            0 => estimate / states.max(1),
            measured => measured,
        };
        (growth, Self::join_bytes_per_state(), self.expected_level())
    }
}

impl<'model> Search<'_, 'model> {
    pub(super) fn level_margin(&self, graph: &Graph<'model>, estimate: usize) -> usize {
        let Some(keys) = &self.renum else {
            return 0;
        };
        keys.margin(
            graph.states.len(),
            estimate,
            crate::memory::read_resident_bytes(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::super::renumber::LevelKeys;
    use super::*;

    #[test]
    fn the_margin_is_the_measured_growth_and_the_join_times_the_next_level() {
        let keys = LevelKeys::new();
        keys.note_width(500, 1000);
        keys.note_width(1500, 2000);
        assert_eq!(keys.expected_level(), 4000);
        let join = LevelKeys::join_bytes_per_state();
        assert!(
            join > 2 * 8 + 2 * 4,
            "the join's own tables are more than the sort keys: {join}"
        );
        assert_eq!(
            keys.margin(1000, 400_000, Some(1_000_000)),
            (400 + join) * 4000
        );
        assert_eq!(
            keys.margin(3000, 900_000, Some(1_800_000)),
            (400 + join) * 4000
        );
        assert_eq!(
            keys.margin(5000, 1_000_000, Some(1_800_000 + 2000 * 1200)),
            (1200 + join) * 4000
        );
        assert_eq!(keys.margin(6000, 1_000_000, None), (1200 + join) * 4000);
    }

    #[test]
    fn the_first_level_is_measured_against_the_initial_states() {
        let keys = LevelKeys::new();
        keys.note_width(100, 1500);
        assert_eq!(keys.expected_level(), 22_500);
    }

    fn old_margin(keys: &LevelKeys, states: usize, estimate: usize) -> usize {
        (estimate / states.max(1)) * keys.expected_level()
    }

    #[test]
    fn a_doubling_level_asks_for_the_move_with_a_clear_margin() {
        let spill_at: usize = 6_442_450_944;
        let keys = LevelKeys::new();
        keys.note_width(1_044_995, 1_047_040);
        keys.note_width(2_092_035, 2_095_104);
        keys.margin(4_187_139, 1_497_000_000, Some(1_734_709_248));
        keys.note_width(4_187_139, 4_191_232);
        let (resident, held) = (3_351_711_744_usize, 2_989_645_649_usize);
        let margin = keys.margin(8_378_371, held, Some(resident as u64));
        assert!(resident + old_margin(&keys, 8_378_371, held) < spill_at);
        assert!(
            resident + margin > spill_at + spill_at / 10,
            "resident {resident} + margin {margin}"
        );
        let before = LevelKeys::new();
        before.note_width(522_000, 523_000);
        before.note_width(1_044_995, 1_047_040);
        assert!(
            1_797_000_000 + before.margin(2_092_035, 800_000_000, Some(979_000_000)) < spill_at
        );
    }

    #[test]
    fn a_first_level_much_wider_than_the_initial_level_asks_at_its_boundary() {
        let spill_at: usize = 6_442_450_944;
        let keys = LevelKeys::new();
        keys.note_width(262_144, 3_931_648);
        let (resident, held) = (1_823_473_664_usize, 1_770_000_000_usize);
        assert!(resident + old_margin(&keys_without_init(), 4_193_792, held) < spill_at);
        let margin = keys.margin(4_193_792, held, Some(resident as u64));
        assert!(
            resident + margin > spill_at,
            "resident {resident} + margin {margin}"
        );
    }

    fn keys_without_init() -> LevelKeys {
        let keys = LevelKeys::new();
        keys.widths[0].store(3_931_648, Ordering::Relaxed);
        keys
    }
}
