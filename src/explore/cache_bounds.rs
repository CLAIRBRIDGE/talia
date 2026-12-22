use super::*;

const MEMO_SHARE: usize = 32;
const VALIDATION_SHARE: usize = 128;
const MEMO_BUCKET: usize = 137;
const VALIDATION_ENTRY: usize = 128;

pub(super) const MEMO_DEFAULT: usize = 1 << 16;
pub(super) const VALIDATION_DEFAULT: usize = 8192;
pub(super) const DOMAINS_DEFAULT: usize = usize::MAX;
const MEMO_MIN: usize = 1 << 10;
const VALIDATION_MIN: usize = 512;
const DOMAINS_MAX: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct CacheBounds {
    pub(super) memo: usize,
    pub(super) validation: usize,
    pub(super) domains: usize,
}

impl Default for CacheBounds {
    fn default() -> Self {
        Self {
            memo: MEMO_DEFAULT,
            validation: VALIDATION_DEFAULT,
            domains: DOMAINS_DEFAULT,
        }
    }
}

impl CacheBounds {
    pub(super) fn for_limit(limit: Option<usize>, workers: usize) -> Self {
        let Some(limit) = limit else {
            return Self::default();
        };
        let tables = workers.max(1).saturating_add(1);
        let memo_share = limit / MEMO_SHARE / tables;
        let mut buckets = 1usize << 10;
        while buckets.saturating_mul(2) * MEMO_BUCKET + 16 <= memo_share {
            buckets *= 2;
        }
        let memo = (buckets / 8 * 7).clamp(MEMO_MIN / 8 * 7, MEMO_DEFAULT);
        let validation = (limit / VALIDATION_SHARE / tables / VALIDATION_ENTRY)
            .clamp(VALIDATION_MIN, VALIDATION_DEFAULT);
        Self {
            memo,
            validation,
            domains: validation.min(DOMAINS_MAX),
        }
    }
}

impl Explorer<'_> {
    pub(super) fn set_cache_bounds(&mut self, limit: Option<usize>, workers: usize) {
        self.cache_bounds = CacheBounds::for_limit(limit, workers);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{backend, check, parser};

    const MIB: usize = 1 << 20;

    #[test]
    fn bounds_follow_limit_and_workers() {
        assert_eq!(CacheBounds::for_limit(None, 12), CacheBounds::default());
        let at = |mib: usize| CacheBounds::for_limit(Some(mib * MIB), 12);
        assert_eq!(
            (at(300).memo, at(300).validation, at(300).domains),
            (3584, 1476, 1476)
        );
        assert_eq!(
            (at(600).memo, at(600).validation, at(600).domains),
            (7168, 2953, 2953)
        );
        assert_eq!(
            (at(1200).memo, at(1200).validation, at(1200).domains),
            (14336, 5907, 4096)
        );
        assert_eq!(
            (at(4096).memo, at(4096).validation, at(4096).domains),
            (57344, 8192, 4096)
        );
        assert!(CacheBounds::for_limit(Some(600 * MIB), 24).memo < at(600).memo);
        let tiny = CacheBounds::for_limit(Some(MIB), 64);
        assert_eq!(
            (tiny.memo, tiny.validation),
            (MEMO_MIN / 8 * 7, VALIDATION_MIN)
        );
        let huge = CacheBounds::for_limit(Some(usize::MAX / 2), 1);
        assert_eq!(
            (huge.memo, huge.validation),
            (MEMO_DEFAULT, VALIDATION_DEFAULT)
        );
    }

    #[test]
    fn memo_bound_fits_its_share_of_the_limit() {
        for mib in [300usize, 600, 1200, 4096] {
            let bounds = CacheBounds::for_limit(Some(mib * MIB), 12);
            let capacity = HashSet::<invariant_memo::Key>::with_capacity_and_hasher(
                bounds.memo,
                Default::default(),
            )
            .capacity();
            assert_eq!(capacity, bounds.memo, "{mib} MiB");
            let buckets = capacity / 7 * 8;
            assert!(buckets.is_power_of_two(), "{mib} MiB");
            let bytes = buckets * MEMO_BUCKET + 16;
            assert!(
                13 * bytes <= mib * MIB / MEMO_SHARE,
                "{mib} MiB: {}",
                13 * bytes
            );
        }
    }

    #[test]
    fn set_cache_bounds_replaces_the_defaults_on_an_explorer() {
        let source =
            "state x: Int\ninit { x = 0 }\nstep { next {} }\nspec main { allow Deadlock }\n";
        let checked = check::check(parser::parse("bounds.tal", source).unwrap()).unwrap();
        let model = backend::resolve::resolve(&checked).unwrap();
        let arena = ValueArena::default();
        let mut explorer = Explorer::new(&model, &checked, &arena);
        assert_eq!(explorer.cache_bounds, CacheBounds::default());
        explorer.set_cache_bounds(Some(600 * MIB), 12);
        assert_eq!(explorer.cache_bounds.memo, 7168);
        explorer.set_cache_bounds(None, 12);
        assert_eq!(explorer.cache_bounds, CacheBounds::default());
    }
}
