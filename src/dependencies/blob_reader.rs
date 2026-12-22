use super::*;
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

pub(super) struct BlobReader<'a> {
    repository: &'a Path,
    process: Option<Batch>,
}
struct Batch {
    child: Child,
    account: Option<crate::observe::account::ChildToken>,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}
impl Batch {
    fn start(repository: &Path) -> Option<Self> {
        let mut child = Command::new("git")
            .arg("-C")
            .arg(repository)
            .args(["cat-file", "--batch"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .ok()?;
        let account = Some(crate::observe::account::child_started(
            "git",
            child.id(),
            false,
        ));
        let input = child.stdin.take().expect("piped batch input");
        let output = BufReader::new(child.stdout.take().expect("piped batch output"));
        Some(Self {
            child,
            account,
            input,
            output,
        })
    }
    fn read(&mut self, object: &str) -> Option<Vec<u8>> {
        writeln!(self.input, "{object}").ok()?;
        self.input.flush().ok()?;
        let mut header = String::new();
        self.output.read_line(&mut header).ok()?;
        let parts = header.split_whitespace().collect::<Vec<_>>();
        if parts.len() != 3 || parts[0] != object || parts[1] != "blob" {
            return None;
        }
        let length = parts[2].parse::<usize>().ok()?;
        let mut bytes = vec![0; length];
        self.output.read_exact(&mut bytes).ok()?;
        let mut newline = [0];
        self.output.read_exact(&mut newline).ok()?;
        (newline == *b"\n").then_some(bytes)
    }
}
impl Drop for Batch {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let status = self.child.wait();
        if let Some(token) = self.account.take() {
            crate::observe::account::child_ended(token, "stop", status.as_ref().ok());
        }
    }
}
impl<'a> BlobReader<'a> {
    pub(super) fn new(repository: &'a Path) -> Self {
        Self {
            repository,
            process: Batch::start(repository),
        }
    }
    pub(super) fn read(&mut self, object: &str) -> Result<Vec<u8>, String> {
        if let Some(bytes) = self.process.as_mut().and_then(|batch| batch.read(object)) {
            return Ok(bytes);
        }
        self.process = None;
        git_output(
            self.repository,
            &["cat-file", "blob", object],
            "read dependency file",
        )
    }
}
