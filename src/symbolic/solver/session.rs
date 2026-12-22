use super::{
    Backend, Sat, Solver, UnknownReason, child::Pipe, linked::Linked, linked_unknown_reason,
    query_timeout_message, resource_reason,
};
use std::{fs, path::Path, time::Instant};

enum Transport {
    Linked(Linked),
    Child(Pipe),
}

pub(crate) struct SmtSolver {
    transport: Transport,
    transcript: Option<String>,
    timeout_ms: u32,
    memory_limit_mb: usize,
    sent_bytes: usize,
    last_answer: Instant,
}

impl SmtSolver {
    pub(crate) fn start(
        backend: &Backend,
        timeout_ms: u128,
        memory_limit_mb: usize,
        retain_transcript: bool,
    ) -> Result<Self, String> {
        let timeout_ms = timeout_ms.min(u32::MAX.into()) as u32;
        let transport = match backend {
            Backend::Linked => Transport::Linked(Linked::new(memory_limit_mb, timeout_ms)?),
            Backend::Child(path) => {
                Transport::Child(Pipe::start(path, timeout_ms, memory_limit_mb)?)
            }
        };
        let mut solver = Self {
            transport,
            transcript: retain_transcript.then(String::new),
            timeout_ms,
            memory_limit_mb,
            sent_bytes: 0,
            last_answer: Instant::now(),
        };
        solver.raw("(set-option :produce-models true)")?;
        solver.raw(&format!("(set-option :timeout {timeout_ms})"))?;
        if matches!(backend, Backend::Child(_)) {
            solver.raw(&format!("(set-option :memory_max_size {memory_limit_mb})"))?;
        }
        Ok(solver)
    }

    #[cfg(test)]
    pub(crate) fn transcript(&self) -> &str {
        self.transcript.as_deref().unwrap_or_default()
    }

    pub(crate) fn save(&self, path: &Path) -> Result<(), String> {
        fs::write(path, self.transcript.as_deref().unwrap_or_default())
            .map_err(|error| format!("cannot write {}: {error}", path.display()))
    }

    pub(crate) fn limit_message(&self, reason: &UnknownReason) -> String {
        match reason {
            UnknownReason::Memory => super::memory_message(self.memory_limit_mb),
            UnknownReason::Timeout => query_timeout_message(self.timeout_ms),
            UnknownReason::Other(reason) => format!("Z3 returned unknown: {reason}"),
        }
    }

    fn command(&mut self, command: &str, wants_response: bool) -> Result<String, String> {
        if super::super::stop::deadline_reached(super::super::stop::job_deadline()) {
            return Err(query_timeout_message(self.timeout_ms));
        }
        self.sent_bytes += command.len() + 1;
        if let Some(transcript) = &mut self.transcript {
            transcript.push_str(command);
            transcript.push('\n');
        }
        match &mut self.transport {
            Transport::Linked(context) => context.eval(command),
            Transport::Child(pipe) => {
                pipe.send(command)?;
                if wants_response {
                    pipe.receive()
                } else {
                    Ok(String::new())
                }
            }
        }
    }
}

impl Solver for SmtSolver {
    fn raw(&mut self, command: &str) -> Result<(), String> {
        self.command(command, false).map(drop)
    }

    fn declare_sort(&mut self, name: &str, arity: usize) -> Result<(), String> {
        self.raw(&format!("(declare-sort {name} {arity})"))
    }

    fn declare_const(&mut self, name: &str, sort: &str) -> Result<(), String> {
        self.raw(&format!("(declare-const {name} {sort})"))
    }

    fn declare_fun(&mut self, name: &str, arguments: &[&str], result: &str) -> Result<(), String> {
        self.raw(&format!(
            "(declare-fun {name} ({}) {result})",
            arguments.join(" ")
        ))
    }

    fn assert(&mut self, term: &str) -> Result<(), String> {
        self.raw(&format!("(assert {term})"))
    }

    fn check_sat(&mut self) -> Result<Sat, String> {
        crate::observe::engine_event("z3_query_begin", || serde_json::json!({}));
        let asked = Instant::now();
        let response = self.command("(check-sat)", true);
        crate::observe::engine_event("z3_query", || {
            serde_json::json!({
                "encode_ms": crate::observe::ms(asked - self.last_answer),
                "sent_bytes": self.sent_bytes,
                "ms": crate::observe::ms(asked.elapsed()),
                "answer": match &response {
                    Ok(text) => text.chars().take(40).collect::<String>(),
                    Err(_) => "error".into(),
                },
            })
        });
        if crate::observe::engine_log_on() {
            super::super::job_log::add_query(
                asked.elapsed().as_nanos() as u64,
                self.sent_bytes as u64,
            );
        }
        self.sent_bytes = 0;
        self.last_answer = Instant::now();
        let linked = matches!(self.transport, Transport::Linked(_));
        check_sat_result(response, linked, || {
            self.command("(get-info :reason-unknown)", true)
        })
    }

    fn get_model(&mut self) -> Result<String, String> {
        self.command("(get-model)", true)
    }

    fn get_values(&mut self, terms: &[String]) -> Result<Vec<(String, String)>, String> {
        if terms.is_empty() {
            return Ok(Vec::new());
        }
        super::sexpr::parse_values(
            &self.command(&format!("(get-value ({}))", terms.join(" ")), true)?,
        )
    }

    fn push(&mut self) -> Result<(), String> {
        self.raw("(push 1)")
    }

    fn pop(&mut self) -> Result<(), String> {
        self.raw("(pop 1)")
    }
}

pub(super) fn check_sat_result(
    response: Result<String, String>,
    linked: bool,
    reason_unknown: impl FnOnce() -> Result<String, String>,
) -> Result<Sat, String> {
    let response = match response {
        Ok(response) => response,
        Err(error) => {
            if !linked
                && error != super::super::stop::RUN_TIMEOUT
                && !error.starts_with("Z3 exceeded its memory limit")
                && let Some(reason) = resource_reason(&error)
            {
                return Ok(Sat::Unknown(reason));
            }
            return Err(error);
        }
    };
    match response.as_str() {
        "sat" => Ok(Sat::Sat),
        "unsat" => Ok(Sat::Unsat),
        "unknown" => {
            let reason = reason_unknown()?;
            let resource = if linked {
                linked_unknown_reason(&reason)
            } else {
                resource_reason(&reason)
            };
            Ok(Sat::Unknown(
                resource.unwrap_or(UnknownReason::Other(reason)),
            ))
        }
        response => Err(format!("unexpected Z3 check-sat response: {response}")),
    }
}
