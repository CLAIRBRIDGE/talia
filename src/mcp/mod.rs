mod index;
mod open;
mod tools;
mod trace;
mod views;

use crate::serve::{self, App, Engine};
use serde_json::{Value, json};
use std::{
    io::{BufRead, Write},
    net::IpAddr,
    path::PathBuf,
    sync::{Arc, Mutex},
    thread,
};

pub(crate) use open::root;

const VERSIONS: [&str; 3] = ["2025-06-18", "2025-03-26", "2024-11-05"];

pub(crate) struct Session {
    app: Arc<App>,
    page: String,
    root: PathBuf,
    given: bool,
    last_check: Mutex<Option<(u64, Value)>>,
    selected: Mutex<Option<(u64, usize)>>,
}

impl Session {
    pub(crate) fn new(app: Arc<App>, page: String, root: PathBuf, given: bool) -> Self {
        Self {
            app,
            page,
            root,
            given,
            last_check: Mutex::new(None),
            selected: Mutex::new(None),
        }
    }
}

pub fn run(
    entry: Option<PathBuf>,
    root: Option<PathBuf>,
    engine: Engine,
    ((host, port), memory_mb): ((IpAddr, u16), Option<usize>),
) -> Result<(), String> {
    let root = open::root(root.as_deref(), entry.as_deref())?;
    let given = entry.is_some();
    let app = serve::app_without_model(entry, engine, memory_mb);
    app.views.serve_agent();
    let listener = serve::bind(host, port)?;
    let address = listener.local_addr().map_err(|error| error.to_string())?;
    serve::warn_if_exposed(address, true, engine);
    let page = serve::page_url(address);
    eprintln!("Serving {page}");
    let session = Arc::new(Session::new(Arc::clone(&app), page, root, given));
    let shared = Arc::clone(&app);
    let http_session = Arc::clone(&session);
    thread::spawn(move || serve::serve_listener(listener, shared, http_session));
    let mut output = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let line = line.map_err(|error| error.to_string())?;
        if line.trim().is_empty() {
            continue;
        }
        if let Some(reply) = handle(&session, &line) {
            writeln!(output, "{reply}")
                .and_then(|()| output.flush())
                .map_err(|error| error.to_string())?;
        }
    }
    Ok(())
}

pub(crate) fn handle(session: &Session, line: &str) -> Option<String> {
    let message: Value = match serde_json::from_str(line) {
        Ok(message) => message,
        Err(error) => return Some(error_reply(Value::Null, -32700, &error.to_string())),
    };
    let Some(object) = message.as_object() else {
        return Some(error_reply(
            Value::Null,
            -32600,
            "a message must be one JSON object",
        ));
    };
    let id = object.get("id")?.clone();
    let Some(method) = object.get("method").and_then(Value::as_str) else {
        return Some(error_reply(id, -32600, "the request has no method"));
    };
    let params = object.get("params");
    let result = match method {
        "initialize" => Ok(initialize(session, params)),
        "ping" => Ok(json!({})),
        "tools/list" => Ok(json!({ "tools": tools::list() })),
        "tools/call" => call(session, params),
        _ => Err((-32601, format!("unknown method {method:?}"))),
    };
    Some(match result {
        Ok(result) => json!({ "jsonrpc": "2.0", "id": id, "result": result }).to_string(),
        Err((code, message)) => error_reply(id, code, &message),
    })
}

fn initialize(session: &Session, params: Option<&Value>) -> Value {
    let requested = params
        .and_then(|params| params.get("protocolVersion"))
        .and_then(Value::as_str);
    let version = VERSIONS
        .into_iter()
        .find(|version| Some(*version) == requested)
        .unwrap_or(VERSIONS[0]);
    json!({
        "protocolVersion": version,
        "capabilities": { "tools": { "listChanged": false } },
        "serverInfo": { "name": "talia", "version": env!("CARGO_PKG_VERSION") },
        "instructions": if session.given {
            format!(
                "Talia checks state machine models written in .tal files. Call model to see the \
                 machines, scenarios and checks, then check to run the checks. Both tools read the \
                 files again after each change on disk. The person sees the same model in the \
                 workbench page at {}; give them that address.",
                session.page
            )
        } else {
            format!(
                "Talia checks state machine models written in .tal files. No model is open yet: \
                 call open with the path of a .tal file under {}, then model to see the machines, \
                 scenarios and checks, and check to run the checks. The person sees the same model \
                 in the workbench page at {}; give them that address.",
                session.root.display(),
                session.page
            )
        },
    })
}

fn call(session: &Session, params: Option<&Value>) -> Result<Value, (i64, String)> {
    let name = params
        .and_then(|params| params.get("name"))
        .and_then(Value::as_str)
        .ok_or((-32602, "tools/call needs a tool name".to_string()))?;
    tools::call(
        session,
        name,
        params.and_then(|params| params.get("arguments")),
    )
}

fn error_reply(id: Value, code: i64, message: &str) -> String {
    json!({ "jsonrpc": "2.0", "id": id, "error": { "code": code, "message": message } }).to_string()
}

#[cfg(test)]
mod open_tests;
#[cfg(test)]
mod tests;
