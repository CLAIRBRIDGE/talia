const CAP_BELOW_MB: usize = 512;

const WORKER_ARENA_RATIO: (usize, usize) = (1, 1);

const EXTRA_ARENAS: usize = 4;

const MIN_ARENAS: usize = 2;

fn arenas_for_workers(workers: usize) -> usize {
    let (numerator, denominator) = WORKER_ARENA_RATIO;
    (workers.max(1) * numerator / denominator.max(1) + EXTRA_ARENAS).max(MIN_ARENAS)
}

fn arenas_half_of_workers(workers: usize) -> usize {
    ((workers.max(1) + 2) / 2).max(MIN_ARENAS)
}

pub fn arena_count(limit_mb: usize, workers: usize, per_worker: bool) -> Option<usize> {
    Some(if limit_mb < CAP_BELOW_MB {
        let by_limit = (limit_mb / 256).clamp(1, workers.max(1) + 1);
        if per_worker {
            by_limit.max(arenas_for_workers(workers))
        } else {
            by_limit
        }
    } else if per_worker {
        arenas_for_workers(workers)
    } else {
        arenas_half_of_workers(workers)
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapParts {
    pub per_worker: bool,
    pub thresholds: bool,
}

impl CapParts {
    pub const ALL: Self = Self {
        per_worker: true,
        thresholds: true,
    };
}

fn fix_thresholds(limit_mb: usize) {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        let bytes = (limit_mb / 64).clamp(1, 8) * (1 << 20);
        // SAFETY: mallopt only sets an allocator parameter.
        unsafe {
            libc::mallopt(libc::M_MMAP_THRESHOLD, MMAP_THRESHOLD_BELOW as libc::c_int);
            libc::mallopt(libc::M_TRIM_THRESHOLD, bytes as libc::c_int);
        }
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    let _ = limit_mb;
}

const MMAP_THRESHOLD_BELOW: usize = 256 << 10;

const TRIM_THRESHOLD_ABOVE: usize = 1 << 20;

fn fix_trim_threshold(bytes: usize) {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        // SAFETY: mallopt only sets an allocator parameter.
        unsafe {
            libc::mallopt(libc::M_TRIM_THRESHOLD, bytes as libc::c_int);
        }
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    let _ = bytes;
}

pub fn cap_arenas(limit_mb: usize, workers: usize) -> Option<usize> {
    cap_arenas_with(limit_mb, workers, CapParts::ALL)
}

pub fn cap_arenas_with(limit_mb: usize, workers: usize, parts: CapParts) -> Option<usize> {
    let count = arena_count(limit_mb, workers, parts.per_worker)?;
    if parts.thresholds {
        if limit_mb < CAP_BELOW_MB {
            fix_thresholds(limit_mb);
        } else {
            fix_trim_threshold(TRIM_THRESHOLD_ABOVE);
        }
    }
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        // SAFETY: mallopt only sets an allocator parameter.
        let done = unsafe { libc::mallopt(libc::M_ARENA_MAX, count as libc::c_int) };
        (done == 1).then_some(count)
    }
    #[cfg(not(all(target_os = "linux", target_env = "gnu")))]
    {
        let _ = count;
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_count_follows_the_limit_and_the_workers() {
        assert_eq!(arena_count(16, 0, false), Some(1));
        assert_eq!(arena_count(300, 12, false), Some(1));
        assert_eq!(arena_count(511, 12, false), Some(1));
        assert_eq!(arena_count(512, 12, false), Some(7));
        assert_eq!(arena_count(600, 12, false), Some(7));
        assert_eq!(arena_count(2048, 8, false), Some(5));
        assert_eq!(arena_count(4096, 32, false), Some(17));
        assert_eq!(arena_count(4096, 1, false), Some(2));
        assert_eq!(arena_count(4096, 0, false), Some(2));
        for workers in 0..=64 {
            assert_eq!(
                arena_count(4096, workers, false),
                Some(((workers.max(1) + 2) / 2).max(2)),
                "{workers} workers"
            );
        }
    }

    #[test]
    fn the_default_count_is_one_arena_for_each_worker_and_four_more() {
        for (workers, expected) in [(1, 5), (8, 12), (12, 16), (28, 32), (32, 36)] {
            assert_eq!(
                arena_count(2048, workers, true),
                Some(expected),
                "{workers} workers"
            );
        }
        assert_eq!(arena_count(4096, 0, true), Some(5));
        assert_eq!(arena_count(512, 12, true), Some(16));
        assert_eq!(arena_count(600, 12, true), Some(16));
        for workers in 0..=64 {
            assert_eq!(
                arena_count(4096, workers, true),
                Some(workers.max(1) + 4),
                "{workers} workers"
            );
            assert!(arena_count(4096, workers, true) >= arena_count(4096, workers, false));
        }
        assert_eq!(WORKER_ARENA_RATIO, (1, 1));
        assert_eq!(EXTRA_ARENAS, 4);
        assert_eq!(arena_count(350, 8, true), Some(12));
        assert_eq!(arena_count(300, 28, true), Some(32));
        assert_eq!(arena_count(511, 28, true), Some(32));
        assert_eq!(arena_count(16, 0, true), Some(5));
        assert_eq!(arena_count(350, 8, false), Some(1));
        assert_eq!(arena_count(300, 28, false), Some(1));
        for limit in [16, 64, 256, 350, 511] {
            for workers in 0..=64 {
                assert!(arena_count(limit, workers, true) >= arena_count(limit, workers, false));
            }
        }
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn each_switch_turns_off_only_its_own_part() {
        if let Ok(mode) = std::env::var("TALIA_PARTS_CHILD") {
            let parts = match mode.as_str() {
                "no-thresholds" => CapParts {
                    thresholds: false,
                    ..CapParts::ALL
                },
                "no-count" => CapParts {
                    per_worker: false,
                    ..CapParts::ALL
                },
                _ => CapParts::ALL,
            };
            let count = cap_arenas_with(600, 12, parts);
            eprintln!("COUNT {}", count.unwrap_or(0));
            let kept = std::thread::spawn(|| {
                drop(std::hint::black_box(vec![1u8; 24 << 20]));
                let blocks: Vec<Vec<u8>> = (0..192)
                    .map(|_| std::hint::black_box(vec![1u8; 64 << 10]))
                    .collect();
                drop(blocks);
                crate::memory::mallinfo::read().expect("mallinfo2").fordblks as u64
            })
            .join()
            .unwrap();
            eprintln!("KEPT {kept}");
            return;
        }
        let run = |mode: &str| -> (usize, u64) {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "memory::arena::tests::each_switch_turns_off_only_its_own_part",
                    "--nocapture",
                ])
                .env("TALIA_PARTS_CHILD", mode)
                .output()
                .unwrap();
            let text = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{text}");
            let find = |key: &str| -> u64 {
                text.lines()
                    .find_map(|line| line.strip_prefix(key).and_then(|n| n.trim().parse().ok()))
                    .unwrap_or_else(|| panic!("no {key} line: {text}"))
            };
            (find("COUNT ") as usize, find("KEPT "))
        };
        let (count_all, kept_all) = run("all");
        let (count_no_thresholds, kept_no_thresholds) = run("no-thresholds");
        let (count_no_count, kept_no_count) = run("no-count");
        assert_eq!(count_all, 16);
        assert_eq!(count_no_thresholds, 16);
        assert_eq!(count_no_count, 7);
        assert!(
            kept_no_thresholds > kept_all,
            "{kept_no_thresholds} against {kept_all}"
        );
        assert!(
            kept_no_count.abs_diff(kept_all) <= 4 << 20,
            "{kept_no_count} against {kept_all}"
        );
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn the_cap_limits_the_arenas_of_a_process() {
        if std::env::var("TALIA_ARENA_CHILD").is_ok() {
            // SAFETY: malloc_stats prints the arena summary to stderr.
            unsafe { libc::malloc_stats() };
            eprintln!("MARK");
            let parts = CapParts {
                per_worker: false,
                thresholds: true,
            };
            assert_eq!(cap_arenas_with(300, 12, parts), Some(1));
            let threads = (0..8)
                .map(|_| std::thread::spawn(|| std::hint::black_box(vec![1u8; 100_000]).len()))
                .collect::<Vec<_>>();
            let kept = threads
                .into_iter()
                .map(|thread| thread.join().unwrap())
                .sum::<usize>();
            assert_eq!(kept, 800_000);
            // SAFETY: malloc_stats prints the arena summary to stderr.
            unsafe { libc::malloc_stats() };
            return;
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "memory::arena::tests::the_cap_limits_the_arenas_of_a_process",
                "--nocapture",
            ])
            .env("TALIA_ARENA_CHILD", "1")
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{text}");
        let (before, after) = text.split_once("MARK").unwrap();
        let before = before.matches("Arena ").count();
        let arenas = after.matches("Arena ").count();
        assert_eq!(arenas, before, "{arenas} arenas: {text}");
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    fn kept_after_a_free(cap: bool) -> u64 {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "memory::arena::tests::the_trim_threshold_child",
                "--nocapture",
            ])
            .env("TALIA_TRIM_CHILD", if cap { "cap" } else { "default" })
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{text}");
        text.lines()
            .find_map(|line| line.strip_prefix("KEPT ").and_then(|n| n.parse().ok()))
            .unwrap_or_else(|| panic!("no KEPT line: {text}"))
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn the_trim_threshold_child() {
        let Ok(mode) = std::env::var("TALIA_TRIM_CHILD") else {
            return;
        };
        if mode == "cap" {
            cap_arenas(600, 12);
        }
        let kept = std::thread::spawn(|| {
            drop(std::hint::black_box(vec![1u8; 24 << 20]));
            let blocks: Vec<Vec<u8>> = (0..192)
                .map(|_| std::hint::black_box(vec![1u8; 64 << 10]))
                .collect();
            drop(blocks);
            let info = crate::memory::mallinfo::read().expect("mallinfo2");
            info.fordblks as u64
        })
        .join()
        .unwrap();
        eprintln!("KEPT {kept}");
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn the_mmap_threshold_child() {
        let Ok(mode) = std::env::var("TALIA_MMAP_CHILD") else {
            return;
        };
        if mode == "cap" {
            cap_arenas(300, 12);
        }
        let mapped = std::thread::spawn(|| {
            drop(std::hint::black_box(vec![1u8; 24 << 20]));
            let block = std::hint::black_box(vec![1u8; 512 << 10]);
            let info = crate::memory::mallinfo::read().expect("mallinfo2");
            drop(block);
            info.hblkhd as u64
        })
        .join()
        .unwrap();
        eprintln!("MAPPED {mapped}");
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn under_512_mib_a_block_of_256_kib_or_more_is_mapped() {
        if std::env::var("TALIA_MMAP_CHILD").is_ok() || std::env::var("TALIA_TRIM_CHILD").is_ok() {
            return;
        }
        let run = |mode: &str| -> u64 {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "memory::arena::tests::the_mmap_threshold_child",
                    "--nocapture",
                ])
                .env("TALIA_MMAP_CHILD", mode)
                .output()
                .unwrap();
            let text = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{text}");
            text.lines()
                .find_map(|line| line.strip_prefix("MAPPED ").and_then(|n| n.parse().ok()))
                .unwrap_or_else(|| panic!("no MAPPED line: {text}"))
        };
        let default = run("default");
        let capped = run("cap");
        assert!(capped >= 512 << 10, "capped {capped}");
        assert!(default < 512 << 10, "default {default}");
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn from_512_mib_the_tops_of_the_arenas_go_back_at_a_free() {
        if std::env::var("TALIA_TRIM_CHILD").is_ok() {
            return;
        }
        let default = kept_after_a_free(false);
        let capped = kept_after_a_free(true);
        assert!(
            capped + (4 << 20) < default,
            "capped {capped} default {default}"
        );
        assert!(capped < 4 << 20, "capped {capped}");
    }
}
