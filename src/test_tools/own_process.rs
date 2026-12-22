use std::process::{Command, Stdio};

pub const MARKER: &str = crate::test_hook!(name "OWN_PROCESS");

fn full_name(module: &str, name: &str) -> String {
    match module.split_once("::") {
        Some((_, rest)) => format!("{rest}::{name}"),
        None => name.to_string(),
    }
}

pub fn proceed(module: &str, name: &str) -> bool {
    let full = full_name(module, name);
    if std::env::var(MARKER).is_ok_and(|marked| marked == full)
        || std::env::var_os("NEXTEST").is_some()
    {
        return true;
    }
    let exe = std::env::current_exe().expect("the path of the test binary");
    let output = Command::new(exe)
        .args(["--exact", &full, "--nocapture", "--test-threads", "1"])
        .env(MARKER, &full)
        .stdin(Stdio::null())
        .output()
        .expect("start the test binary");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.status.success() && text.contains("test result: ok. 1 passed"),
        "the test {full} in its own process: {:?}\n{text}",
        output.status
    );
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_name_is_the_path_below_the_crate() {
        assert_eq!(
            full_name("talia::serve::kept::tests", "t"),
            "serve::kept::tests::t"
        );
        assert_eq!(
            full_name("it::native::memory_safety::bound", "t"),
            "native::memory_safety::bound::t"
        );
        assert_eq!(full_name("talia", "t"), "t");
    }

    #[test]
    fn a_test_runs_itself_in_a_child_process_that_holds_only_that_test() {
        if !proceed(
            module_path!(),
            "a_test_runs_itself_in_a_child_process_that_holds_only_that_test",
        ) {
            return;
        }
        if std::env::var_os(MARKER).is_some() {
            assert_eq!(std::env::args().filter(|a| a == "--exact").count(), 1);
            assert!(std::env::args().any(|a| a == "--test-threads"));
        }
    }
}
