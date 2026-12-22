use super::*;

pub(super) const SIGKILL: i32 = 9;

pub(super) struct CommandResult {
    pub(super) returncode: Option<i32>,
    pub(super) timed_out: bool,
    pub(super) interrupted: bool,
    pub(super) output: String,
    pub(super) signal: Option<i32>,
    pub(super) memory_limit_mb: Option<usize>,
    pub(super) os_memory_limit: bool,
}

fn terminate_child(child: &mut Child, tool: &str) -> Result<std::process::ExitStatus, String> {
    #[cfg(unix)]
    {
        let process_group = -(child.id() as libc::pid_t);
        // SAFETY: the child was placed in a dedicated process group before exec.
        let result = unsafe { libc::kill(process_group, libc::SIGKILL) };
        if result == -1 {
            let error = std::io::Error::last_os_error();
            if error.raw_os_error() != Some(libc::ESRCH) {
                return Err(format!("cannot stop {tool}: {error}"));
            }
        }
    }
    #[cfg(windows)]
    {
        let killed_tree = Command::new("taskkill")
            .args(["/PID", &child.id().to_string(), "/T", "/F"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|status| status.success());
        if !killed_tree {
            child
                .kill()
                .map_err(|error| format!("cannot stop {tool}: {error}"))?;
        }
    }
    #[cfg(not(any(unix, windows)))]
    child
        .kill()
        .map_err(|error| format!("cannot stop {tool}: {error}"))?;
    child
        .wait()
        .map_err(|error| format!("cannot reap {tool}: {error}"))
}

fn output_reader(
    reader: impl Read + Send + 'static,
) -> std::sync::mpsc::Receiver<std::io::Result<Vec<u8>>> {
    let (sender, receiver) = std::sync::mpsc::channel();
    thread::spawn(move || {
        let mut reader = reader;
        let mut bytes = Vec::new();
        let result = reader.read_to_end(&mut bytes).map(|_| bytes);
        let _ = sender.send(result);
    });
    receiver
}

pub(crate) fn tool_output(
    program: &Path,
    arguments: &[String],
    timeout: Duration,
    tool: &str,
) -> Result<String, String> {
    let result = run_command(
        &program.to_string_lossy(),
        arguments,
        Path::new("."),
        timeout,
        tool,
    )?;
    if result.timed_out {
        return Err(format!("{tool} timed out after {timeout:?}"));
    }
    if result.interrupted {
        return Err(format!("{tool} was interrupted"));
    }
    if result.returncode != Some(0) {
        return Err(format!("{tool} exited with {:?}", result.returncode));
    }
    Ok(result.output)
}

pub(super) fn run_command(
    program: &str,
    arguments: &[String],
    directory: &Path,
    timeout: Duration,
    tool: &str,
) -> Result<CommandResult, String> {
    run_command_configured(program, arguments, directory, timeout, tool, &[])
}

pub(super) fn run_command_configured(
    program: &str,
    arguments: &[String],
    directory: &Path,
    timeout: Duration,
    tool: &str,
    extra_env: &[(std::ffi::OsString, std::ffi::OsString)],
) -> Result<CommandResult, String> {
    if interrupted() {
        return Ok(CommandResult {
            returncode: None,
            timed_out: false,
            interrupted: true,
            output: String::new(),
            signal: None,
            memory_limit_mb: None,
            os_memory_limit: false,
        });
    }
    let mut command = Command::new(program);
    if tool == "Apalache" {
        command.env("JVM_ARGS", crate::tooling::apalache_jvm_arguments());
    }
    command
        .args(arguments)
        .current_dir(directory)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (name, value) in extra_env {
        command.env(name, value);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        #[cfg(target_os = "linux")]
        let parent = std::process::id() as libc::pid_t;
        // SAFETY: this runs after fork and calls only async-signal-safe
        // functions (setpgid, prctl, getppid).
        unsafe {
            command.pre_exec(move || {
                if libc::setpgid(0, 0) == -1 {
                    return Err(std::io::Error::last_os_error());
                }
                #[cfg(target_os = "linux")]
                {
                    if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) == -1 {
                        return Err(std::io::Error::last_os_error());
                    }
                    if libc::getppid() != parent {
                        return Err(std::io::Error::from_raw_os_error(libc::ESRCH));
                    }
                }
                Ok(())
            });
        }
    }
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        const CREATE_NEW_PROCESS_GROUP: u32 = 0x0000_0200;
        command.creation_flags(CREATE_NEW_PROCESS_GROUP);
    }
    let mut child = command
        .spawn()
        .map_err(|error| format!("cannot run {tool}: {error}"))?;
    let account = crate::observe::account::child_started_at(
        tool,
        child.id(),
        cfg!(unix),
        command.get_program(),
    );
    let out = output_reader(child.stdout.take().unwrap());
    let err = output_reader(child.stderr.take().unwrap());
    let started = Instant::now();
    let (status, timed_out, was_interrupted) = loop {
        if let Some(status) = child
            .try_wait()
            .map_err(|error| format!("cannot wait for {tool}: {error}"))?
        {
            break (status, false, false);
        }
        if interrupted() {
            break (terminate_child(&mut child, tool)?, false, true);
        }
        if started.elapsed() >= timeout {
            break (terminate_child(&mut child, tool)?, true, false);
        }
        thread::sleep(Duration::from_millis(20));
    };
    let how = if timed_out {
        "timeout"
    } else if was_interrupted {
        "interrupt"
    } else {
        "exit"
    };
    crate::observe::account::child_ended(account, how, Some(&status));
    let deadline = if timed_out || was_interrupted {
        Instant::now() + Duration::from_millis(200)
    } else {
        started + timeout
    };
    let collect = |reader: std::sync::mpsc::Receiver<std::io::Result<Vec<u8>>>, stream| {
        reader
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
            .map_err(|error| {
                format!("cannot collect {tool} {stream} before the output deadline: {error}")
            })?
            .map_err(|error| format!("cannot read {tool} {stream}: {error}"))
    };
    let collected = collect(out, "stdout").and_then(|mut output| {
        output.extend(collect(err, "stderr")?);
        Ok(output)
    });
    let output = match collected {
        Ok(output) => output,
        Err(error) => {
            terminate_child(&mut child, tool)?;
            return Err(error);
        }
    };
    #[cfg(unix)]
    let signal = {
        use std::os::unix::process::ExitStatusExt;
        status.signal()
    };
    #[cfg(not(unix))]
    let signal = None;
    Ok(CommandResult {
        returncode: status.code(),
        timed_out,
        interrupted: was_interrupted,
        output: String::from_utf8_lossy(&output).into_owned(),
        signal,
        memory_limit_mb: None,
        os_memory_limit: false,
    })
}
