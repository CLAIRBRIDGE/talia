use super::*;
use crate::observe::engine_log::{close_within, lock_within};

const LOCK_WAIT: Duration = Duration::from_millis(250);
const CHILD_WAIT: Duration = Duration::from_millis(400);

pub fn end_with_parent(command: &mut std::process::Command) -> &mut std::process::Command {
    #[cfg(all(target_os = "linux", feature = "native"))]
    {
        use std::os::unix::process::CommandExt;
        let parent = std::process::id() as libc::pid_t;
        // SAFETY: this runs after fork and calls only async-signal-safe functions (prctl,
        // getppid).
        unsafe {
            command.pre_exec(move || {
                if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) == -1 {
                    return Err(std::io::Error::last_os_error());
                }
                if libc::getppid() != parent {
                    return Err(std::io::Error::from_raw_os_error(libc::ESRCH));
                }
                Ok(())
            });
        }
    }
    command
}

impl Account {
    pub(crate) fn stop_children(&self, stop: impl Fn(u32, bool)) {
        for (child, _) in &self.children {
            stop(child.pid, child.group);
        }
        for child in &self.groups {
            stop(child.pid, true);
        }
    }

    pub(crate) fn remove_folders(&mut self, remove: impl Fn(&Path) -> bool) -> Vec<PathBuf> {
        let (removed, kept) = std::mem::take(&mut self.folders)
            .into_iter()
            .partition(|path| remove(path));
        self.folders = kept;
        removed
    }
}

pub fn stop_at_last_resort(first: Vec<(&'static str, serde_json::Value)>) {
    let mut events = first;
    let left = lock_within(&ACCOUNT, LOCK_WAIT).map(|mut account| {
        account.stop_children(stop_child);
        let started = Instant::now();
        while started.elapsed() < CHILD_WAIT
            && account.any_left(child_alive, group_alive, |_| false)
        {
            std::thread::sleep(Duration::from_millis(10));
        }
        for path in account.remove_folders(remove_folder) {
            events.push((
                "temp_removed",
                json!({ "path": path.display().to_string(), "ok": true }),
            ));
        }
        account.leftovers(child_alive, group_alive, Path::exists)
    });
    for leftover in left.iter().flatten() {
        eprintln!("leftover: {leftover}");
        events.push(("leftover", leftover_fields(leftover)));
    }
    events.push((
        "exit_check",
        json!({ "leftovers": left.as_ref().map(Vec::len), "last_resort": true }),
    ));
    close_within(LOCK_WAIT, events);
}

fn stop_child(pid: u32, group: bool) {
    #[cfg(all(unix, feature = "native"))]
    {
        let mut status = 0;
        // SAFETY: waitpid with WNOHANG on a pid of our own child only reaps it when it has
        // ended.
        let waited = unsafe { libc::waitpid(pid as libc::pid_t, &mut status, libc::WNOHANG) };
        let target = if group {
            -(pid as libc::pid_t)
        } else if waited == 0 {
            pid as libc::pid_t
        } else {
            return;
        };
        // SAFETY: SIGKILL to our own child or to the group that it leads.
        unsafe { libc::kill(target, libc::SIGKILL) };
    }
    #[cfg(not(all(unix, feature = "native")))]
    {
        let _ = (pid, group);
    }
}

fn remove_folder(path: &Path) -> bool {
    std::fs::remove_dir_all(path).is_ok() || !path.exists()
}

#[cfg(all(test, unix, feature = "native"))]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader};
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::{Command, Stdio};

    fn gone(pid: u32) -> bool {
        let started = Instant::now();
        while started.elapsed() < Duration::from_secs(5) {
            if !running(pid) {
                return true;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        false
    }

    #[test]
    fn the_last_resort_stop_kills_each_child_and_group_and_removes_each_folder() {
        let mut sleeper = Command::new("sleep").arg("30").spawn().unwrap();
        let mut leader = Command::new("sh")
            .args(["-c", "sleep 30 & echo $!; wait"])
            .stdout(Stdio::piped())
            .process_group(0)
            .spawn()
            .unwrap();
        let mut line = String::new();
        BufReader::new(leader.stdout.take().unwrap())
            .read_line(&mut line)
            .unwrap();
        let member: u32 = line.trim().parse().unwrap();
        let folder = std::env::temp_dir().join(format!(
            "talia-last-resort-test-{}-{}",
            std::process::id(),
            sleeper.id()
        ));
        std::fs::create_dir(&folder).unwrap();
        std::fs::write(folder.join("state"), "x").unwrap();

        let mut account = Account::new();
        account.start("Z3", sleeper.id(), false);
        account.start("TLC", leader.id(), true);
        account.made(&folder);
        account.stop_children(stop_child);
        assert_eq!(sleeper.wait().unwrap().signal(), Some(libc::SIGKILL));
        assert_eq!(leader.wait().unwrap().signal(), Some(libc::SIGKILL));
        assert!(
            gone(member),
            "the member {member} of the group outlived the stop"
        );
        assert_eq!(
            account.remove_folders(remove_folder).as_slice(),
            std::slice::from_ref(&folder)
        );
        assert!(!folder.exists());
        assert!(
            account
                .leftovers(child_alive, group_alive, Path::exists)
                .is_empty()
        );
    }
}
