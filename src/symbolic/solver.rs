mod child;
mod linked;
mod session;
mod sexpr;

use std::path::PathBuf;

pub(crate) use session::SmtSolver;
pub(crate) use sexpr::SExpr;

pub(crate) enum Backend {
    Linked,
    Child(PathBuf),
}

impl Backend {
    pub(crate) fn configured() -> Result<Self, String> {
        match configured_program()? {
            Some(path) => {
                static WARN: std::sync::Once = std::sync::Once::new();
                WARN.call_once(|| {
                    eprintln!(
                        "warning: using Z3 from TALIA_Z3 ({}), not linked Z3 {}; results may differ",
                        path.display(),
                        linked_version()
                    );
                });
                Ok(Self::Child(path))
            }
            None => Ok(Self::Linked),
        }
    }
}

#[doc(hidden)]
pub fn configured_program() -> Result<Option<PathBuf>, String> {
    let Some(path) = std::env::var_os("TALIA_Z3").filter(|value| !value.is_empty()) else {
        return Ok(None);
    };
    let path = PathBuf::from(path);
    crate::tooling::find_executable(&path.to_string_lossy())
        .map(Some)
        .ok_or_else(|| format!("Z3 binary not found at {} (from TALIA_Z3)", path.display()))
}

#[doc(hidden)]
pub fn discover() -> Result<(), String> {
    configured_program().map(drop)
}

pub fn linked_version() -> &'static str {
    linked::version()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sat {
    Sat,
    Unsat,
    Unknown(UnknownReason),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnknownReason {
    Timeout,
    Memory,
    Other(String),
}

pub trait Solver {
    fn raw(&mut self, command: &str) -> Result<(), String>;
    fn declare_sort(&mut self, name: &str, arity: usize) -> Result<(), String>;
    fn declare_const(&mut self, name: &str, sort: &str) -> Result<(), String>;
    fn declare_fun(&mut self, name: &str, arguments: &[&str], result: &str) -> Result<(), String>;
    fn assert(&mut self, term: &str) -> Result<(), String>;
    fn check_sat(&mut self) -> Result<Sat, String>;
    fn get_model(&mut self) -> Result<String, String>;
    fn get_values(&mut self, terms: &[String]) -> Result<Vec<(String, String)>, String>;
    fn push(&mut self) -> Result<(), String>;
    fn pop(&mut self) -> Result<(), String>;
}

fn answer(text: &str) -> Result<String, String> {
    let text = text.trim();
    if text.starts_with("(error") {
        Err(format!("Z3 error: {text}"))
    } else {
        Ok(text.into())
    }
}

fn resource_reason(message: &str) -> Option<UnknownReason> {
    reported_resource_reason(message).or_else(|| {
        message
            .to_ascii_lowercase()
            .contains("canceled")
            .then_some(UnknownReason::Timeout)
    })
}

fn reported_resource_reason(message: &str) -> Option<UnknownReason> {
    let message = message.to_ascii_lowercase();
    if message.contains("memory") || message.contains("out of mem") {
        Some(UnknownReason::Memory)
    } else if message.contains("timeout") {
        Some(UnknownReason::Timeout)
    } else {
        None
    }
}

fn linked_unknown_reason(message: &str) -> Option<UnknownReason> {
    match message
        .strip_prefix("(:reason-unknown \"")
        .and_then(|reason| reason.strip_suffix("\")"))
    {
        Some("timeout" | "canceled") => Some(UnknownReason::Timeout),
        _ => reported_resource_reason(message).filter(|reason| *reason == UnknownReason::Memory),
    }
}

fn query_timeout_message(timeout_ms: u32) -> String {
    if timeout_ms.is_multiple_of(1000) {
        format!("Z3 timeout after {} seconds", timeout_ms / 1000)
    } else {
        format!("Z3 timeout after {timeout_ms} ms")
    }
}

pub(super) fn memory_message(limit_mb: usize) -> String {
    let limit = if limit_mb.is_multiple_of(1024) {
        format!("{} GB", limit_mb / 1024)
    } else {
        format!("{limit_mb} MB")
    };
    format!("Z3 exceeded its memory limit of {limit}")
}

pub fn interrupted_error() -> String {
    format!("Z3 check interrupted by {}", crate::trace::interrupt_name())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_get_value_pairs_and_negative_integers() {
        assert_eq!(
            sexpr::parse_values("((x 1) (y (- 2)) ((select a 0) true))").unwrap(),
            [
                ("x".into(), "1".into()),
                ("y".into(), "(- 2)".into()),
                ("(select a 0)".into(), "true".into())
            ]
        );
    }

    #[test]
    fn classifies_z3_resource_limit_messages() {
        assert_eq!(
            resource_reason("out of memory"),
            Some(UnknownReason::Memory)
        );
        assert_eq!(
            resource_reason("(:reason-unknown \"timeout\")"),
            Some(UnknownReason::Timeout)
        );
        assert_eq!(memory_message(8192), "Z3 exceeded its memory limit of 8 GB");
        assert_eq!(memory_message(1), "Z3 exceeded its memory limit of 1 MB");
    }

    #[test]
    fn linked_session_retains_scope_and_reports_invalid_smt() {
        let mut solver = SmtSolver::start(&Backend::Linked, 1000, 8192, true).unwrap();
        solver.declare_const("x", "Int").unwrap();
        solver.assert("(= x 7)").unwrap();
        solver.push().unwrap();
        solver.assert("(= x 8)").unwrap();
        assert_eq!(solver.check_sat().unwrap(), Sat::Unsat);
        solver.pop().unwrap();
        assert_eq!(solver.check_sat().unwrap(), Sat::Sat);
        assert_eq!(
            solver.get_values(&["x".into()]).unwrap(),
            [("x".into(), "7".into())]
        );
        assert!(
            solver
                .raw("(assert missing)")
                .unwrap_err()
                .contains("missing")
        );
        assert!(solver.transcript().contains("(set-option :timeout 1000)\n"));
        assert!(solver.transcript().ends_with("(assert missing)\n"));
        assert!(!solver.transcript().contains("memory_max_size"));
    }

    #[cfg(unix)]
    #[test]
    fn unexpected_solver_exit_preserves_status_and_stderr() {
        use std::{fs, os::unix::fs::PermissionsExt};
        let path = std::env::temp_dir().join(format!("talia-z3-crash-{}", std::process::id()));
        fs::write(&path, "#!/bin/sh\necho 'synthetic z3 crash' >&2\nexit 23\n").unwrap();
        let mut permissions = fs::metadata(&path).unwrap().permissions();
        permissions.set_mode(0o700);
        fs::set_permissions(&path, permissions).unwrap();
        let error = match SmtSolver::start(&Backend::Child(path.clone()), 1000, 64, true) {
            Ok(mut solver) => solver.check_sat().unwrap_err(),
            Err(error) => error,
        };
        fs::remove_file(path).unwrap();
        assert!(error.contains("status exit status: 23"), "{error}");
        assert!(error.contains("synthetic z3 crash"), "{error}");
        assert!(!error.contains("memory limit"), "{error}");
        assert!(!error.contains("timeout"), "{error}");
    }
}
