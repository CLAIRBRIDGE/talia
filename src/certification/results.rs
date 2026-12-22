use crate::clock::Instant;
use std::{
    io::Read,
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    time::Duration,
};

pub const CHECKER: &str = "talia-ref";
pub const CHECKER_ENV: &str = "TALIA_REF_BIN";
pub const FORMAT: &str = "talia-ref-trace";
pub const FORMAT_VERSION: u32 = 2;
pub const FIX: &str = "Use the talia-ref of the same release, next to talia, or build it from the same source (cd proofs && lake build talia-ref) and set TALIA_REF_BIN to proofs/.lake/build/bin/talia-ref";

pub struct Checker {
    pub path: PathBuf,
    pub lean: String,
    pub sha256: String,
}

pub fn locate() -> Result<PathBuf, String> {
    if let Some(path) = std::env::var_os(CHECKER_ENV).filter(|path| !path.is_empty()) {
        let path = std::path::absolute(PathBuf::from(&path)).map_err(|error| {
            format!(
                "{CHECKER_ENV} names {}: {error}",
                Path::new(&path).display()
            )
        })?;
        return if path.is_file() {
            Ok(path)
        } else {
            Err(format!(
                "{CHECKER_ENV} names {}, which is no file",
                path.display()
            ))
        };
    }
    let exe = std::env::current_exe()
        .map_err(|error| format!("cannot find the talia program: {error}"))?;
    let folder = exe.parent().unwrap_or(Path::new("."));
    let path = folder.join(format!("{CHECKER}{}", std::env::consts::EXE_SUFFIX));
    if path.is_file() {
        Ok(path)
    } else {
        Err(format!(
            "the Lean checker {CHECKER} is not next to talia (in {}) and {CHECKER_ENV} is not set",
            folder.display()
        ))
    }
}

pub fn open() -> Result<Checker, String> {
    let path = locate()?;
    let ran = run(&path, &["--version".as_ref()], Duration::from_secs(30))?;
    if ran.timed_out || ran.code != Some(0) {
        return Err(format!(
            "{} --version gives no answer ({})",
            path.display(),
            ran.end()
        ));
    }
    let stdout = String::from_utf8_lossy(&ran.stdout);
    let mut lines = stdout.lines();
    let first = lines.next().unwrap_or("");
    if first != format!("{CHECKER}\t{FORMAT}\t{FORMAT_VERSION}") {
        return Err(format!(
            "{} writes the output format {:?}; this talia reads {FORMAT} {FORMAT_VERSION}",
            path.display(),
            first.replace('\t', " ")
        ));
    }
    let lean = lines
        .next()
        .and_then(|line| line.strip_prefix("lean\t"))
        .ok_or_else(|| format!("{} --version gives no Lean version", path.display()))?
        .to_string();
    let bytes =
        std::fs::read(&path).map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    Ok(Checker {
        path,
        lean,
        sha256: super::checksum(&bytes),
    })
}

pub struct Ran {
    pub code: Option<i32>,
    pub signal: Option<i32>,
    pub stdout: Vec<u8>,
    pub stderr: String,
    pub timed_out: bool,
    pub interrupted: bool,
}

impl Ran {
    pub fn end(&self) -> String {
        let how = match (self.code, self.signal) {
            _ if self.timed_out => "it reached the time limit".to_string(),
            _ if self.interrupted => "the run was interrupted".to_string(),
            (Some(code), _) => format!("exit code {code}"),
            (None, Some(signal)) => format!("signal {signal}"),
            (None, None) => "no exit code".to_string(),
        };
        match self.stderr.lines().find(|line| !line.trim().is_empty()) {
            Some(line) => format!("{how}: {}", line.trim()),
            None => how,
        }
    }
}

fn collect(reader: impl Read + Send + 'static) -> std::sync::mpsc::Receiver<Vec<u8>> {
    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let mut reader = reader;
        let mut bytes = Vec::new();
        let _ = reader.read_to_end(&mut bytes);
        let _ = sender.send(bytes);
    });
    receiver
}

const OUTPUT_WAIT: Duration = Duration::from_secs(2);

pub fn run(path: &Path, arguments: &[&std::ffi::OsStr], limit: Duration) -> Result<Ran, String> {
    let mut command = Command::new(path);
    command
        .args(arguments)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    crate::observe::account::end_with_parent(&mut command);
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        // SAFETY: this runs after fork and calls only setpgid, which is async-signal-safe. The
        // checker leads its own process group, so that a stop ends each process of it.
        unsafe {
            command.pre_exec(|| {
                if libc::setpgid(0, 0) == -1 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }
    let mut child = command
        .spawn()
        .map_err(|error| format!("cannot run {}: {error}", path.display()))?;
    let token = crate::observe::account::child_started_at(
        CHECKER,
        child.id(),
        cfg!(unix),
        path.as_os_str(),
    );
    let out = collect(child.stdout.take().expect("piped stdout"));
    let err = collect(child.stderr.take().expect("piped stderr"));
    let started = Instant::now();
    let stop = |child: &mut std::process::Child| -> std::io::Result<ExitStatus> {
        #[cfg(unix)]
        // SAFETY: a signal to the process group that the child leads (setpgid above).
        unsafe {
            libc::kill(-(child.id() as libc::pid_t), libc::SIGKILL);
        }
        let _ = child.kill();
        child.wait()
    };
    let (status, how) = loop {
        match child.try_wait() {
            Ok(Some(status)) => break (Ok(status), "exit"),
            Ok(None) => {}
            Err(error) => break (stop(&mut child).map_err(|_| error), "stop"),
        }
        if crate::trace::interrupted_by_signal() {
            break (stop(&mut child), "interrupt");
        }
        if started.elapsed() >= limit {
            break (stop(&mut child), "timeout");
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    crate::observe::account::child_ended(token, how, status.as_ref().ok());
    let status = status.map_err(|error| format!("cannot wait for {CHECKER}: {error}"))?;
    let stdout = out.recv_timeout(OUTPUT_WAIT).unwrap_or_default();
    let stderr =
        String::from_utf8_lossy(&err.recv_timeout(OUTPUT_WAIT).unwrap_or_default()).into_owned();
    #[cfg(unix)]
    let signal = {
        use std::os::unix::process::ExitStatusExt;
        status.signal()
    };
    #[cfg(not(unix))]
    let signal = None;
    Ok(Ran {
        code: status.code(),
        signal,
        stdout,
        stderr,
        timed_out: how == "timeout",
        interrupted: how == "interrupt",
    })
}
