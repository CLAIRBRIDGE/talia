#![cfg(unix)]
use serde_json::Value;
use std::os::unix::process::CommandExt;
use std::process::Command;

const GRID: &str = "tests/fixtures/level_disk/grid.tal";
const HARD: libc::rlim_t = 256;

#[test]
fn a_search_on_disk_completes_with_a_hard_limit_of_256_open_files() {
    let folder = std::env::temp_dir().join(format!("talia-nofile-hard-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", GRID, "--scenario", "safe", "--workers", "32"])
        .args([
            "--fingerprint",
            "--recent-states",
            "1",
            "--memory-limit",
            "512",
            "--json",
        ])
        .env("XDG_CACHE_HOME", &folder)
        .env("TALIA_TEST_SPILL_AT_STATES", "60")
        .env("TALIA_TEST_SEEN_AT_STATES", "100")
        .env("TALIA_TEST_LEVEL_CHUNK", "3");
    // SAFETY: `pre_exec` runs in the child between fork and exec; setrlimit is async-signal-safe
    // and allocates nothing. Lowering both limits is always allowed.
    unsafe {
        command.pre_exec(|| {
            let set = libc::rlimit {
                rlim_cur: HARD,
                rlim_max: HARD,
            };
            if libc::setrlimit(libc::RLIMIT_NOFILE, &set) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let output = command.output().unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!text.contains("Too many open files"), "{text}");
    assert_eq!(output.status.code(), Some(0), "{text}");
    let report: Value = serde_json::from_slice(&output.stdout).expect("a JSON report");
    assert_eq!(report["jobs"][0]["actual"], "Holds", "{text}");
    assert_eq!(report["jobs"][0]["states"], 1681, "{text}");
    let _ = std::fs::remove_dir_all(&folder);
}
