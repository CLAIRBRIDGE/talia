use std::{
    path::Path,
    time::{Duration, Instant},
};

use talia_fuzz::run::run_words;

#[test]
fn a_child_is_stopped_at_the_deadline_of_the_command() {
    let words: Vec<String> = ["sleep", "120"].iter().map(|s| s.to_string()).collect();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let start = Instant::now();
    let deadline = start + Duration::from_secs(2);
    let done = run_words(&words, dir, None, Duration::from_secs(300), Some(deadline));
    assert!(done.cut, "a run that the deadline stops is marked as cut");
    assert!(
        start.elapsed() < Duration::from_secs(10),
        "took {:?}",
        start.elapsed()
    );
    let late = run_words(&words, dir, None, Duration::from_secs(300), Some(deadline));
    assert!(
        late.cut && late.seconds == 0.0,
        "no run starts after the deadline"
    );
}

#[test]
fn a_stop_ends_the_processes_that_the_child_started() {
    let mark = format!("31{}", std::process::id() % 100_000);
    let script = format!("sleep {mark} & sleep {mark} & wait");
    let words: Vec<String> = ["sh", "-c", script.as_str()]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let deadline = Instant::now() + Duration::from_secs(1);
    let done = run_words(&words, dir, None, Duration::from_secs(300), Some(deadline));
    assert!(done.cut);
    std::thread::sleep(Duration::from_millis(300));
    let left = std::process::Command::new("pgrep")
        .args(["-f", &format!("^sleep {mark}$")])
        .output()
        .expect("run pgrep");
    assert!(
        left.stdout.is_empty(),
        "still running: {}",
        String::from_utf8_lossy(&left.stdout)
    );
}

#[test]
fn a_subcommand_with_one_minute_ends_within_it() {
    let binary = env!("CARGO_BIN_EXE_talia-fuzz");
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join("deadline-out");
    let start = Instant::now();
    let status = std::process::Command::new(binary)
        .args([
            "selftest-sleep",
            "--bin",
            "/bin/sleep",
            "--minutes",
            "1",
            "--no-cgroup",
            "--out",
        ])
        .arg(&out)
        .status()
        .expect("run talia-fuzz");
    let took = start.elapsed();
    let _ = std::fs::remove_dir_all(&out);
    assert!(took < Duration::from_secs(62), "took {took:?}");
    assert!(
        took > Duration::from_secs(50),
        "the sleep was cut too early: {took:?}"
    );
    assert!(status.code().is_some());
}
