#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NofileLimits {
    pub soft_before: u64,
    pub soft_after: u64,
    pub hard: u64,
    pub error: Option<i32>,
}

const MOST: u64 = 1 << 20;

pub fn target_soft(hard: u64, system_cap: u64) -> u64 {
    hard.min(system_cap).min(MOST)
}

#[cfg(all(feature = "native", unix))]
mod system {
    use super::*;

    #[cfg(target_os = "macos")]
    fn system_cap() -> u64 {
        let mut cap = 10_240u64;
        let mut value: libc::c_int = 0;
        let mut size = std::mem::size_of::<libc::c_int>();
        // SAFETY: a read of one integer by name into a buffer of its size.
        let done = unsafe {
            libc::sysctlbyname(
                c"kern.maxfilesperproc".as_ptr(),
                (&mut value as *mut libc::c_int).cast(),
                &mut size,
                std::ptr::null_mut(),
                0,
            )
        };
        if done == 0 && value > 0 {
            cap = cap.min(value as u64);
        }
        cap
    }

    #[cfg(not(target_os = "macos"))]
    fn system_cap() -> u64 {
        u64::MAX
    }

    fn get() -> Option<libc::rlimit> {
        let mut limit = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        // SAFETY: getrlimit writes one `rlimit` through the pointer.
        (unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) } == 0).then_some(limit)
    }

    pub fn soft() -> Option<u64> {
        get().map(|limit| limit.rlim_cur)
    }

    pub fn raise() -> Option<NofileLimits> {
        let mut limit = get()?;
        let soft_before = limit.rlim_cur;
        let hard = limit.rlim_max;
        let wanted = target_soft(hard, system_cap());
        let mut error = None;
        if soft_before < wanted {
            limit.rlim_cur = wanted as libc::rlim_t;
            // SAFETY: setrlimit reads one `rlimit` through the pointer.
            if unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &limit) } != 0 {
                error = std::io::Error::last_os_error().raw_os_error();
            }
        }
        let soft_after = get().map_or(soft_before, |now| now.rlim_cur);
        Some(NofileLimits {
            soft_before,
            soft_after,
            hard,
            error,
        })
    }
}

#[cfg(all(feature = "native", unix))]
static LIMITS: std::sync::OnceLock<Option<NofileLimits>> = std::sync::OnceLock::new();

pub fn raise_nofile_limit() -> Option<NofileLimits> {
    #[cfg(all(feature = "native", unix))]
    {
        *LIMITS.get_or_init(system::raise)
    }
    #[cfg(not(all(feature = "native", unix)))]
    {
        None
    }
}

pub fn soft_limit() -> Option<u64> {
    #[cfg(all(feature = "native", unix))]
    {
        system::soft().filter(|&limit| limit != u64::MAX)
    }
    #[cfg(not(all(feature = "native", unix)))]
    {
        None
    }
}

pub fn threads_under_limit(soft: u64, fixed: u64, per_thread: u64, wanted: usize) -> usize {
    let room = soft.saturating_sub(fixed) / per_thread.max(1);
    usize::try_from(room)
        .unwrap_or(usize::MAX)
        .clamp(1, wanted.max(1))
}

pub fn record_nofile_limit() {
    #[cfg(all(feature = "native", unix))]
    if let Some(Some(limits)) = LIMITS.get() {
        let value = |bytes: u64| (bytes != u64::MAX).then_some(bytes);
        crate::observe::engine_event("nofile_limit", || {
            serde_json::json!({
                "soft_before": value(limits.soft_before),
                "soft_after": value(limits.soft_after),
                "hard": value(limits.hard),
                "error": limits.error,
            })
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_threads_of_a_pass_follow_the_descriptor_budget() {
        assert_eq!(threads_under_limit(256, 33, 156, 32), 1);
        assert_eq!(threads_under_limit(256, 33, 27, 28), 8);
        assert_eq!(threads_under_limit(1 << 20, 33, 156, 64), 64);
        assert_eq!(threads_under_limit(10, 33, 27, 4), 1);
    }

    #[test]
    fn the_target_is_the_hard_limit_under_the_caps() {
        assert_eq!(target_soft(4096, u64::MAX), 4096);
        assert_eq!(target_soft(u64::MAX, u64::MAX), MOST);
        assert_eq!(target_soft(u64::MAX, 10_240), 10_240);
        assert_eq!(target_soft(256, 10_240), 256);
        assert_eq!(target_soft(1 << 30, u64::MAX), MOST);
    }
}
