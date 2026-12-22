use super::*;

enum ApalacheMemoryLimit {
    #[cfg(target_os = "linux")]
    SystemdScope {
        program: PathBuf,
        runtime_dir: Option<std::ffi::OsString>,
    },
    Unenforced(String),
}

fn apalache_memory_limit() -> &'static ApalacheMemoryLimit {
    static LIMIT: std::sync::OnceLock<ApalacheMemoryLimit> = std::sync::OnceLock::new();
    LIMIT.get_or_init(probe_apalache_memory_limit)
}

pub fn apalache_memory_note() -> Option<String> {
    match apalache_memory_limit() {
        #[cfg(target_os = "linux")]
        ApalacheMemoryLimit::SystemdScope { .. } => None,
        ApalacheMemoryLimit::Unenforced(reason) => Some(format!(
            "Apalache's built-in Z3 memory is not enforced ({reason}); only its Java heap and direct memory are bounded"
        )),
    }
}

#[cfg(not(target_os = "linux"))]
fn probe_apalache_memory_limit() -> ApalacheMemoryLimit {
    ApalacheMemoryLimit::Unenforced("this platform has no OS memory limit Talia can apply".into())
}

#[cfg(target_os = "linux")]
fn probe_apalache_memory_limit() -> ApalacheMemoryLimit {
    const PROBE_BYTES: u64 = 64 * 1024 * 1024;
    if !Path::new("/sys/fs/cgroup/cgroup.controllers").is_file() {
        return ApalacheMemoryLimit::Unenforced("cgroup v2 is not mounted".into());
    }
    let Some(program) = crate::tooling::find_executable("systemd-run") else {
        return ApalacheMemoryLimit::Unenforced("systemd-run is not installed".into());
    };
    let runtime_dir = env::var_os("XDG_RUNTIME_DIR")
        .is_none()
        .then(|| {
            // SAFETY: getuid has no preconditions and cannot fail.
            let uid = unsafe { libc::getuid() };
            PathBuf::from(format!("/run/user/{uid}"))
        })
        .filter(|path| path.is_dir())
        .map(PathBuf::into_os_string);
    let directory = env::temp_dir();
    let mut arguments = systemd_scope_arguments(64);
    arguments.extend([
        "/bin/sh".into(),
        "-c".into(),
        r#"cat "/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)/memory.max""#.into(),
    ]);
    let extra_env = runtime_dir
        .iter()
        .map(|value| (std::ffi::OsString::from("XDG_RUNTIME_DIR"), value.clone()))
        .collect::<Vec<_>>();
    let unavailable = |detail: &str| {
        ApalacheMemoryLimit::Unenforced(format!(
            "no systemd user scope with a cgroup memory limit is available: {detail}"
        ))
    };
    match run_command_configured(
        &program.to_string_lossy(),
        &arguments,
        &directory,
        Duration::from_secs(30),
        "systemd-run",
        &extra_env,
    ) {
        Ok(result)
            if result.returncode == Some(0) && result.output.trim() == PROBE_BYTES.to_string() =>
        {
            ApalacheMemoryLimit::SystemdScope {
                program,
                runtime_dir,
            }
        }
        Ok(result) => unavailable(
            result
                .output
                .lines()
                .map(str::trim)
                .find(|line| !line.is_empty())
                .unwrap_or("systemd-run failed"),
        ),
        Err(error) => unavailable(&error),
    }
}

#[cfg(target_os = "linux")]
fn systemd_scope_arguments(memory_mb: usize) -> Vec<String> {
    vec![
        "--user".into(),
        "--scope".into(),
        "--quiet".into(),
        "--collect".into(),
        "-p".into(),
        format!("MemoryMax={memory_mb}M"),
        "-p".into(),
        "MemorySwapMax=0".into(),
        "--".into(),
    ]
}

pub(super) fn apalache_budget_arguments(configured: &str, memory: JvmBudget) -> String {
    let stack = configured
        .split_ascii_whitespace()
        .rfind(|argument| argument.starts_with("-Xss"))
        .unwrap_or(crate::tooling::java_stack_argument());
    let budget = format!(
        "-Xmx{}m -XX:MaxDirectMemorySize={}m {stack}",
        memory.heap_mb, memory.direct_mb
    );
    let configured = configured.trim();
    if configured.is_empty() {
        budget
    } else {
        format!("{configured} {budget}")
    }
}

fn apalache_path_env() -> Option<std::ffi::OsString> {
    let java_dir = env::var_os("TALIA_JAVA")
        .filter(|value| !value.is_empty())
        .and_then(|value| PathBuf::from(value).parent().map(Path::to_path_buf))
        .filter(|dir| !dir.as_os_str().is_empty())
        .or_else(|| {
            env::var_os("JAVA_HOME")
                .filter(|value| !value.is_empty())
                .map(|home| PathBuf::from(home).join("bin"))
        })?;
    let mut dirs = vec![java_dir];
    if let Some(existing) = env::var_os("PATH") {
        dirs.extend(env::split_paths(&existing));
    }
    env::join_paths(dirs).ok()
}

pub(super) fn run_apalache_command(
    program: &str,
    arguments: &[String],
    directory: &Path,
    timeout: Duration,
    memory: JvmBudget,
) -> Result<CommandResult, String> {
    let jvm_args =
        apalache_budget_arguments(&std::env::var("JVM_ARGS").unwrap_or_default(), memory);
    let temporary = std::path::absolute(directory).unwrap_or_else(|_| directory.to_path_buf());
    let mut extra_env = vec![
        (
            std::ffi::OsString::from("JVM_ARGS"),
            std::ffi::OsString::from(jvm_args),
        ),
        (
            std::ffi::OsString::from("TMPDIR"),
            temporary.into_os_string(),
        ),
    ];
    if let Some(path) = apalache_path_env() {
        extra_env.push((std::ffi::OsString::from("PATH"), path));
    }
    let mut result = match apalache_memory_limit() {
        #[cfg(target_os = "linux")]
        ApalacheMemoryLimit::SystemdScope {
            program: systemd_run,
            runtime_dir,
        } => {
            if let Some(runtime_dir) = runtime_dir {
                extra_env.push(("XDG_RUNTIME_DIR".into(), runtime_dir.clone()));
            }
            let mut wrapped = systemd_scope_arguments(memory.total_mb);
            wrapped.push(program.into());
            wrapped.extend(arguments.iter().cloned());
            let mut result = run_command_configured(
                &systemd_run.to_string_lossy(),
                &wrapped,
                directory,
                timeout,
                "Apalache",
                &extra_env,
            )?;
            if result.returncode == Some(1)
                && let Some(line) = result.output.lines().next()
                && line.starts_with("Failed to ")
                && ["bus", "scope", "unit"]
                    .iter()
                    .any(|word| line.contains(word))
            {
                return Err(format!(
                    "cannot start Apalache under its {} MB memory limit: {}",
                    memory.total_mb,
                    line.trim()
                ));
            }
            result.os_memory_limit = true;
            result
        }
        ApalacheMemoryLimit::Unenforced(_) => run_command_configured(
            program, arguments, directory, timeout, "Apalache", &extra_env,
        )?,
    };
    result.memory_limit_mb = Some(memory.total_mb);
    Ok(result)
}
