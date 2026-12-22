use super::*;

#[derive(Clone, Debug)]
pub(super) struct SiteCounts {
    pub(super) chooses: Vec<usize>,
    pub(super) actions: Vec<usize>,
}

impl SiteCounts {
    pub(super) fn new(explorer: &Explorer<'_>) -> Self {
        Self {
            chooses: vec![0; explorer.model.actions.len()],
            actions: vec![0; explorer.model.symbols.len()],
        }
    }

    pub(super) fn record(&mut self, choose_site: Option<usize>, action: usize) {
        if let Some(id) = choose_site {
            self.chooses[id] += 1;
        } else {
            self.actions[action] += 1;
        }
    }

    pub(super) fn take_rows(&mut self, total: &mut SiteCounts) -> Vec<(bool, u32, u32)> {
        let mut rows = Vec::new();
        for (choose, (own, sum)) in [
            (true, (&mut self.chooses, &mut total.chooses)),
            (false, (&mut self.actions, &mut total.actions)),
        ] {
            for (index, (own, sum)) in own.iter_mut().zip(sum.iter_mut()).enumerate() {
                if *own > 0 {
                    rows.push((choose, index as u32, *own as u32));
                    *sum += *own;
                    *own = 0;
                }
            }
        }
        rows
    }

    pub(super) fn add_rows(&mut self, rows: &[(bool, u32, u32)]) {
        for &(choose, index, count) in rows {
            let counts = if choose {
                &mut self.chooses
            } else {
                &mut self.actions
            };
            counts[index as usize] += count as usize;
        }
    }

    pub(super) fn merge(&mut self, other: Self) {
        for (count, other) in self.chooses.iter_mut().zip(other.chooses) {
            *count += other;
        }
        for (count, other) in self.actions.iter_mut().zip(other.actions) {
            *count += other;
        }
    }
}
