use crate::trace;

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

pub const TLC_URL: &str =
    "https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar";

pub const TLC_JAR_NAME: &str = "tla2tools-1.7.4.jar";

static TEMP_ID: AtomicU64 = AtomicU64::new(0);

const JAVA_STACK_ARGUMENT: &str = include_str!("../tool-stack.conf");

pub(crate) fn java_stack_argument() -> &'static str {
    JAVA_STACK_ARGUMENT.trim()
}

pub(crate) fn apalache_jvm_arguments() -> String {
    let configured = env::var("JVM_ARGS").unwrap_or_default();
    if configured
        .split_ascii_whitespace()
        .any(|argument| argument.starts_with("-Xss"))
    {
        configured
    } else if configured.is_empty() {
        java_stack_argument().into()
    } else {
        format!("{configured} {}", java_stack_argument())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_modern_and_legacy_java_versions() {
        assert_eq!(
            parse_java_version("openjdk version \"21.0.5\" 2024-10-15"),
            Some(("21.0.5".into(), 21))
        );
        assert_eq!(
            parse_java_version("java version \"1.8.0_402\""),
            Some(("1.8.0_402".into(), 8))
        );
    }

    #[test]
    fn windows_executable_names_use_pathext_without_host_cfg() {
        assert_eq!(
            executable_names("apalache-mc", true, Some(".EXE;.CMD")),
            ["apalache-mc.EXE", "apalache-mc.CMD"]
        );
        assert_eq!(
            executable_names("talia.exe", true, Some(".EXE;.CMD")),
            ["talia.exe"]
        );
        assert_eq!(executable_names("lean", false, None), ["lean"]);
    }

    #[test]
    fn windows_discovery_finds_exe_without_running_on_windows() {
        let directory = std::env::temp_dir().join(format!(
            "talia-executable-discovery-{}-{}",
            std::process::id(),
            TEMP_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&directory).unwrap();
        let executable = directory.join("apalache-mc.EXE");
        fs::write(&executable, b"fixture").unwrap();
        let path = env::join_paths([&directory]).unwrap();
        let discovered = find_executable_in("apalache-mc", Some(&path), true, Some(".EXE;.CMD"));
        assert_eq!(discovered, Some(fs::canonicalize(&executable).unwrap()));
        fs::remove_dir_all(directory).unwrap();
    }
}

mod discovery;
#[cfg(feature = "native")]
mod doctor;
mod setup;

pub use discovery::JavaStatus;
pub use discovery::cache_dir;
pub use discovery::cache_jar;
#[cfg(test)]
use discovery::executable_names;
pub use discovery::find_executable;
#[cfg(test)]
use discovery::find_executable_in;
pub use discovery::java_status;
pub use discovery::missing_jar_message;
#[cfg(test)]
use discovery::parse_java_version;
pub(crate) use discovery::tlc_jar_path;
#[cfg(feature = "native")]
pub use doctor::doctor;
#[cfg(feature = "native")]
use setup::ScratchDirectory;
pub use setup::SetupResult;
pub use setup::setup;
