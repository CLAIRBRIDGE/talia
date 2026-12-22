use crate::explore::site_counts::SiteCounts;

#[derive(Default)]
pub(super) struct SiteRows {
    rows: Vec<(u32, u32, u32)>,
}

impl SiteRows {
    pub(super) fn take_delta(
        &mut self,
        key: usize,
        delta: &mut SiteCounts,
        counts: &mut SiteCounts,
    ) {
        crate::ledger_scope!(RenumberCut);
        let chooses = delta.chooses.len();
        for (index, (own, total)) in delta
            .chooses
            .iter_mut()
            .zip(&mut counts.chooses)
            .enumerate()
        {
            if *own > 0 {
                self.rows.push((key as u32, index as u32, *own as u32));
                *total += *own;
                *own = 0;
            }
        }
        for (index, (own, total)) in delta
            .actions
            .iter_mut()
            .zip(&mut counts.actions)
            .enumerate()
        {
            if *own > 0 {
                self.rows
                    .push((key as u32, (chooses + index) as u32, *own as u32));
                *total += *own;
                *own = 0;
            }
        }
    }

    pub(super) fn append(&mut self, other: &mut SiteRows) {
        crate::ledger_scope!(RenumberCut);
        self.rows.append(&mut other.rows);
    }

    pub(super) fn clear(&mut self) {
        self.rows.clear();
    }

    pub(super) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn add_through(&self, last: usize, counts: &mut SiteCounts) {
        let chooses = counts.chooses.len();
        for &(key, slot, count) in &self.rows {
            if key as usize > last {
                continue;
            }
            let slot = slot as usize;
            if slot < chooses {
                counts.chooses[slot] += count as usize;
            } else {
                counts.actions[slot - chooses] += count as usize;
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Cut {
    pub(super) source: usize,
    pub(super) t: i64,
    pub(super) through: bool,
}

impl Cut {
    pub(super) fn keeps(&self, source: usize, t: i64) -> bool {
        (source as i64, t) < (self.source as i64, self.t)
            || (self.through && (source as i64, t) == (self.source as i64, self.t))
    }

    pub(super) fn end(&self) -> (usize, i64) {
        (self.source, if self.through { self.t + 1 } else { self.t })
    }

    pub(super) fn first(cuts: &[Option<Cut>]) -> Option<Cut> {
        cuts.iter().flatten().copied().min_by_key(Cut::end)
    }
}
