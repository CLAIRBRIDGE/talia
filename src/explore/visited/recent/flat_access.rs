use super::*;

impl Visited {
    pub(in crate::explore) fn flat_load(&self) -> (usize, usize, usize) {
        self.flat.as_ref().map_or((0, 0, 0), flat::FlatSeen::load)
    }

    pub(in crate::explore) fn flat_growth_bytes(&self, table_bytes: usize) -> usize {
        self.flat
            .as_ref()
            .map_or(table_bytes, |flat| flat.growth_bytes(table_bytes))
    }

    #[cfg(test)]
    pub(in crate::explore) fn flat_contains(&self, fp: Fingerprint) -> bool {
        self.flat.as_ref().expect("a flat seen set").contains(fp)
    }

    pub(in crate::explore) fn flat_recent_holds(&self, fp: Fingerprint) -> bool {
        self.flat
            .as_ref()
            .expect("a flat seen set")
            .recent_holds(fp, &self.recent_clock)
    }

    pub(in crate::explore) fn flat_insert(&self, fp: Fingerprint) -> bool {
        self.flat.as_ref().expect("a flat seen set").insert(fp)
    }

    pub(in crate::explore) fn flat_insert_with_id(
        &self,
        fp: Fingerprint,
        take_id: &dyn Fn() -> Option<usize>,
    ) -> Option<(bool, u32)> {
        self.flat
            .as_ref()
            .expect("a flat seen set")
            .insert_with_id(fp, take_id)
    }

    pub(in crate::explore) fn flat_set_id(&self, fp: Fingerprint, id: u32) {
        self.flat.as_ref().expect("a flat seen set").set_id(fp, id);
    }

    pub(in crate::explore) fn flat_sweep_counts(&self) -> [u64; 256] {
        let mut partitions = [0u64; 256];
        self.flat
            .as_ref()
            .expect("a flat seen set")
            .sweep_sort(&mut partitions);
        partitions
    }

    pub(in crate::explore) fn flat_sweep_bounded(
        &self,
        bytes: usize,
        observe: &mut dyn FnMut(usize),
        stopped: &mut dyn FnMut() -> bool,
        each: &mut dyn FnMut(Fingerprint) -> Result<(), String>,
    ) -> Result<(), String> {
        self.flat
            .as_ref()
            .expect("a flat seen set")
            .sweep_bounded(bytes, observe, stopped, each)
    }

    pub(in crate::explore) fn flat_sweep_ids_bounded(
        &self,
        bytes: usize,
        observe: &mut dyn FnMut(usize),
        stopped: &mut dyn FnMut() -> bool,
        each: &mut dyn FnMut(Fingerprint, u32) -> Result<(), String>,
    ) -> Result<(), String> {
        self.flat
            .as_ref()
            .expect("a flat seen set")
            .sweep_ids_bounded(bytes, observe, stopped, each)
    }

    pub(in crate::explore) fn flat_retain_bounded(
        &self,
        cap: usize,
        cache: bool,
        observe: &mut dyn FnMut(usize, usize, usize),
    ) -> Result<(), String> {
        self.flat.as_ref().expect("a flat seen set").retain_bounded(
            self.recent_clock.epoch(),
            cap,
            cache,
            observe,
        )
    }

    #[cfg(test)]
    pub(in crate::explore) fn flat_sweep_for_retention(
        &self,
        count: &mut dyn FnMut(&[u64; 256]) -> Result<(), String>,
        each: &mut dyn FnMut(Fingerprint) -> Result<(), String>,
    ) -> Result<(), String> {
        let flat = self.flat.as_ref().expect("a flat seen set");
        let mut partitions = [0u64; 256];
        flat.sweep_sort(&mut partitions);
        count(&partitions).and_then(|()| flat.sweep_each(each))
    }
}
