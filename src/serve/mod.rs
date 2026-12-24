mod http;
#[cfg(test)]
pub(crate) use http::app;
pub use http::{DEFAULT_HOST, parse_host, run, run_with_engine, run_with_report};
pub(crate) use http::{app_without_model, bind, page_url, serve_listener, warn_if_exposed};

mod events;
use events::serve_events;
mod snapshot;
use snapshot::{RevisionCache, Snapshot};
mod model;
use model::model_json_from_files;
mod checking;
mod decision;
pub(crate) use checking::Asker;
use checking::{check_error_json, check_json_limited, compile_native, diagnostic, report_envelope};
#[cfg(test)]
use checking::{check_json_from_files, check_json_within};
mod stepping;
mod views;
use stepping::{step_start_json, step_successors_json};
mod graph_route;
mod grid;
mod grid_route;
mod kept;
mod previews;
mod refinement;
mod walks;
use kept::KeptResults;
pub(crate) use views::{NoAnswer, Views};
use walks::Walks;

use crate::clock::Instant;
#[cfg(test)]
use crate::parser;
use crate::{backend, check, explore, modules, plan, trace, view};
use serde::{Deserialize, Serialize, ser::SerializeMap};
use std::{
    fs,
    io::{Read, Write},
    net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, TcpStream},
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    },
    thread,
    time::{Duration, SystemTime},
};

pub const PROTOCOL: &str = "talia-serve-v1";
const UI: &str = include_str!("ui.html");
pub(crate) const CHECK_TIMEOUT: Duration = Duration::from_secs(60);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Engine {
    #[default]
    Native,
    Tlc,
}

impl Engine {
    fn name(self) -> &'static str {
        match self {
            Self::Native => "native",
            Self::Tlc => "tlc",
        }
    }
}

#[derive(Serialize)]
struct Diagnostic<'a> {
    stage: &'a str,
    message: &'a str,
    source: Option<&'a crate::ast::Span>,
}

fn json<T: Serialize>(value: &T) -> String {
    serde_json::to_string(value).expect("serve protocol values are JSON serializable")
}

fn raw<T: Serialize>(value: &T) -> Box<serde_json::value::RawValue> {
    serde_json::value::to_raw_value(value).expect("serve protocol values are JSON serializable")
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Request {
    method: String,
    path: String,
    host: Option<String>,
    origin: Option<String>,
    body: String,
}

impl Request {
    fn parse(value: &str) -> Result<Self, String> {
        let line = value.lines().next().ok_or("empty request")?;
        let mut parts = line.split_whitespace();
        let method = parts.next().ok_or("request method is missing")?;
        let target = parts.next().ok_or("request target is missing")?;
        let version = parts.next().ok_or("HTTP version is missing")?;
        if parts.next().is_some() || !version.starts_with("HTTP/") || !target.starts_with('/') {
            return Err("invalid request line".into());
        }
        let head = value.split_once("\r\n\r\n").map_or(value, |(head, _)| head);
        let header = |wanted: &str| {
            head.lines().skip(1).find_map(|line| {
                let (name, field) = line.split_once(':')?;
                name.trim()
                    .eq_ignore_ascii_case(wanted)
                    .then(|| field.trim().to_string())
            })
        };
        Ok(Self {
            method: method.into(),
            path: target.split('?').next().unwrap_or(target).into(),
            host: header("host"),
            origin: header("origin"),
            body: value
                .split_once("\r\n\r\n")
                .map(|(_, body)| body.to_string())
                .unwrap_or_default(),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ResponseKind {
    Fixed,
    Events,
    Check,
    StepStart,
    StepSuccessors,
    Views,
    Grid,
    Refinement,
    Graph,
    Mcp,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Response {
    status: u16,
    content_type: &'static str,
    allow: Option<&'static str>,
    body: String,
    kind: ResponseKind,
}

impl Response {
    fn fixed(status: u16, content_type: &'static str, body: String) -> Self {
        Self {
            status,
            content_type,
            allow: None,
            body,
            kind: ResponseKind::Fixed,
        }
    }

    fn method_not_allowed(allow: Option<&'static str>) -> Self {
        Self {
            status: 405,
            content_type: "application/json",
            allow,
            body: http::error_json("method not allowed"),
            kind: ResponseKind::Fixed,
        }
    }

    fn control(kind: ResponseKind) -> Self {
        Self {
            status: 200,
            content_type: "text/plain; charset=utf-8",
            allow: None,
            body: String::new(),
            kind,
        }
    }
}

pub(crate) struct App {
    revisions: RevisionCache,
    engine: Engine,
    checking: AtomicBool,
    walks: Walks,
    pub(crate) views: Views,
    previews: previews::Previews,
    kept: KeptResults,
    timeout: Duration,
    memory_limit_mb: Option<usize>,
}

impl App {
    pub(crate) fn model_json(&self) -> String {
        model_json_from_files(&self.revisions)
    }

    pub(crate) fn check_json(&self, body: &str, timeout: Duration, asker: Asker) -> (u16, String) {
        if self
            .checking
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            let busy = http::busy_response();
            return (busy.status, busy.body);
        }
        let _guard = CheckGuard(&self.checking);
        let limits = (timeout, self.memory_limit_mb);
        check_json_limited(
            &self.revisions,
            &self.kept,
            body,
            self.engine,
            limits,
            asker,
        )
    }

    pub(crate) fn revision(&self) -> u64 {
        self.revisions.snapshot().revision
    }

    pub(crate) fn has_model(&self) -> bool {
        self.revisions.has_entry()
    }

    pub(crate) fn open(&self, entry: PathBuf) -> Result<String, String> {
        let candidate = RevisionCache::new(vec![entry.clone()]);
        let model = model_json_from_files(&candidate);
        let valid = serde_json::from_str::<serde_json::Value>(&model)
            .ok()
            .is_some_and(|value| value["diagnostics"].as_array().is_some_and(Vec::is_empty));
        if !valid {
            return Err(model);
        }
        self.revisions.open(entry);
        Ok(self.model_json())
    }

    pub(crate) fn graph_json(&self, body: &str) -> (u16, String) {
        graph_route::graph_json(&self.revisions, &self.kept, body)
    }

    pub(crate) fn refinement_json(&self, body: &str) -> (u16, String) {
        refinement::refinement_json(&self.revisions, &self.kept, body)
    }

    pub(crate) fn grid_json(&self, body: &str) -> (u16, String) {
        grid_route::grid_json(&self.revisions, &self.kept, body)
    }
}

type Walk = Arc<Mutex<Option<StepSession>>>;

struct StepSession {
    identity: Arc<()>,
    scenario: String,
    states: Vec<explore::StoredState>,
    state_ids: std::collections::HashMap<explore::StoredState, usize>,
    source_revision: u64,
}

struct CheckGuard<'a>(&'a AtomicBool);

impl Drop for CheckGuard<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

struct ReportEnvelope<'a> {
    preview: Option<bool>,
    busy: Option<bool>,
    human: bool,
    cached: bool,
    graph_kept: Option<u64>,
    clauses: bool,
    decision_flow: Option<&'a serde_json::value::RawValue>,
    report: &'a trace::Report,
}

impl Serialize for ReportEnvelope<'_> {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let mut map = serializer.serialize_map(None)?;
        map.serialize_entry("protocol", PROTOCOL)?;
        if let Some(preview) = self.preview {
            map.serialize_entry("preview", &preview)?;
        }
        if let Some(busy) = self.busy {
            map.serialize_entry("busy", &busy)?;
        }
        if self.cached {
            map.serialize_entry("cached", &true)?;
        }
        map.serialize_entry("format", "talia-check-v1")?;
        if let Some(run) = self.graph_kept {
            map.serialize_entry("graph_kept", &true)?;
            map.serialize_entry("run", &run)?;
        } else if let Some(graph) = &self.report.graph {
            map.serialize_entry("graph", graph)?;
        }
        if let Some(flow) = self.decision_flow {
            map.serialize_entry("decision_flow", flow)?;
        }
        if let Some(reason) = &self.report.graph_omitted {
            map.serialize_entry("graph_omitted", reason)?;
        }
        if let Some(selection) = &self.report.selection {
            map.serialize_entry("selection", selection)?;
        }
        if let Some(stopped) = &self.report.stopped {
            map.serialize_entry("stopped", &stopped.cause)?;
        }
        if self.human {
            map.serialize_entry("human", &self.report.human())?;
        }
        let displayed = self.report.displayed_jobs();
        let mut jobs = serde_json::to_value(&displayed).map_err(serde::ser::Error::custom)?;
        if let Some(values) = jobs.as_array_mut() {
            for (value, job) in values.iter_mut().zip(&displayed) {
                let Some(dependencies) = value
                    .get_mut("depends_on")
                    .and_then(serde_json::Value::as_array_mut)
                else {
                    continue;
                };
                for (dependency, source) in dependencies.iter_mut().zip(&job.depends_on) {
                    if let Some(object) = dependency.as_object_mut() {
                        object.insert(
                            "meaning".into(),
                            serde_json::Value::String(source.meaning.clone()),
                        );
                    }
                }
            }
        }
        map.serialize_entry("jobs", &jobs)?;
        map.serialize_entry("warnings", &self.report.displayed_warnings())?;
        if self.clauses && !self.report.clauses.is_empty() {
            map.serialize_entry("clauses", &self.report.clauses)?;
        }
        map.serialize_entry("diagnostics", &[] as &[()])?;
        map.end()
    }
}

#[derive(Serialize)]
struct NamedValue {
    name: String,
    value: trace::Value,
}

#[derive(Serialize)]
struct StateWire {
    id: String,
    values: Vec<NamedValue>,
}

#[cfg(test)]
mod host_tests;
#[cfg(test)]
mod open_tests;
#[cfg(test)]
mod stepping_tests;
#[cfg(test)]
mod tests;
