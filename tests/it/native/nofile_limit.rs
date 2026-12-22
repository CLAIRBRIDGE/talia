#![cfg(unix)]
use serde_json::Value;
use std::os::unix::process::CommandExt;
use std::process::Command;

const GRID: &str = "tests/fixtures/level_disk/grid.tal";
const SOFT: libc::rlim_t = 128;

fn hard_limit() -> libc::rlim_t {
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    // SAFETY: getrlimit writes one `rlimit` through the pointer.
    assert_eq!(
        unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) },
        0
    );
    limit.rlim_max
}

#[test]
fn a_search_on_disk_completes_with_a_soft_limit_of_128_open_files() {
    let hard = hard_limit();
    if hard < 256 {
        eprintln!("skipped: the hard limit of open files is {hard}, under 256");
        return;
    }
    let folder = std::env::temp_dir().join(format!("talia-nofile-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let log = folder.join("engine.jsonl");
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", GRID, "--scenario", "safe", "--workers", "32"])
        .args([
            "--fingerprint",
            "--recent-states",
            "1",
            "--memory-limit",
            "512",
        ])
        .args(["--engine-log", log.to_str().unwrap(), "--json"])
        .env("XDG_CACHE_HOME", &folder)
        .env("TALIA_TEST_SPILL_AT_STATES", "60")
        .env("TALIA_TEST_SEEN_AT_STATES", "100")
        .env("TALIA_TEST_LEVEL_CHUNK", "3");
    // SAFETY: `pre_exec` runs in the child between fork and exec; setrlimit is async-signal-safe
    // and allocates nothing.
    unsafe {
        command.pre_exec(|| {
            let mut now = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            if libc::getrlimit(libc::RLIMIT_NOFILE, &mut now) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            let set = libc::rlimit {
                rlim_cur: SOFT,
                rlim_max: now.rlim_max,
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
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(!text.contains("Too many open files"), "{text}");
    let report: Value = serde_json::from_slice(&output.stdout).expect("a JSON report");
    let job = &report["jobs"][0];
    assert_eq!(job["actual"], "Holds", "{job}");
    assert_eq!(job["states"], 1681, "{job}");
    assert_eq!(job["transitions"], 4880, "{job}");
    let events: Vec<Value> = std::fs::read_to_string(&log)
        .unwrap()
        .lines()
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect();
    assert!(
        events.iter().any(|event| event["event"] == "seen_move"),
        "no seen_move"
    );
    let limit = events
        .iter()
        .find(|event| event["event"] == "nofile_limit")
        .expect("the engine log names the limits");
    assert_eq!(limit["soft_before"], 128, "{limit}");
    assert!(limit["soft_after"].as_u64().unwrap() > 128, "{limit}");
    assert!(limit["error"].is_null(), "{limit}");
    let _ = std::fs::remove_dir_all(&folder);
}
