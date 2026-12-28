use super::*;

const KEEPALIVE_INTERVAL: Duration = Duration::from_secs(15);

pub(super) fn serve_events(
    stream: &mut TcpStream,
    cache: &RevisionCache,
    views: &Views,
    previews: &previews::Previews,
) -> Result<(), String> {
    let opened = cache.opened();
    let page = views.open_page();
    let mut agent = views.agent_works_on(page.id);
    let head = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nCache-Control: no-cache\r\nX-Accel-Buffering: no\r\nX-Talia-Protocol: {}\r\nConnection: keep-alive\r\n\r\n: connected\n\n{}",
        PROTOCOL,
        sse_event("page", &page_json(page.id, agent))
    );
    stream
        .write_all(head.as_bytes())
        .and_then(|_| stream.flush())
        .map_err(|error| error.to_string())?;
    let mut previous = cache.snapshot().revision;
    let mut awaited: Option<u64> = None;
    let mut next_poll = Instant::now();
    let mut next_keepalive = Instant::now() + KEEPALIVE_INTERVAL;
    loop {
        thread::sleep(Duration::from_millis(50));
        let mut wrote = false;
        for command in views.take_commands(page.id) {
            write_event(stream, "view", &command)?;
            wrote = true;
        }
        if views.agent_works_on(page.id) != agent {
            agent = !agent;
            write_event(stream, "page", &page_json(page.id, agent))?;
            wrote = true;
        }
        if let Some(revision) = awaited
            && let Some(payload) = previews.payload(revision)
        {
            awaited = None;
            write_event(stream, "preview", &payload)?;
            wrote = true;
        }
        if wrote {
            next_keepalive = Instant::now() + KEEPALIVE_INTERVAL;
        }
        let now = Instant::now();
        if now >= next_keepalive {
            next_keepalive = now + KEEPALIVE_INTERVAL;
            write_keepalive(stream)?;
        }
        if now < next_poll {
            continue;
        }
        next_poll = now + Duration::from_millis(300);
        if cache.opened() != opened {
            let snapshot = cache.snapshot();
            let names: Vec<&str> = snapshot.files().into_iter().map(|(name, _)| name).collect();
            let sources = serde_json::json!({ "protocol": PROTOCOL, "sources": names });
            write_event(stream, "opened", &sources.to_string())?;
            return Ok(());
        }
        let snapshot = cache.snapshot();
        let current = snapshot.revision;
        if current != previous {
            previous = current;
            let model = snapshot.model_json();
            write_event(stream, "model", &model)?;
            next_keepalive = Instant::now() + KEEPALIVE_INTERVAL;
            if model.contains("\"model\":null") {
                awaited = None;
                previews.clear(current);
            } else {
                awaited = Some(current);
                previews.start(current, move |cancelled| {
                    preview_json_from_snapshot(&snapshot, cancelled)
                });
            }
        }
    }
}

fn write_keepalive(stream: &mut TcpStream) -> Result<(), String> {
    stream
        .write_all(b": keepalive\n\n")
        .and_then(|_| stream.flush())
        .map_err(|error| error.to_string())
}

fn page_json(id: u64, agent: bool) -> String {
    serde_json::json!({ "id": id, "agent": agent }).to_string()
}

pub(super) fn write_event(stream: &mut TcpStream, name: &str, payload: &str) -> Result<(), String> {
    let event = sse_event(name, payload);
    stream
        .write_all(event.as_bytes())
        .and_then(|_| stream.flush())
        .map_err(|error| error.to_string())
}

pub(super) fn sse_event(name: &str, payload: &str) -> String {
    format!("event: {name}\ndata: {payload}\n\n")
}

#[cfg(test)]
pub(super) fn preview_json_from_files(
    cache: &RevisionCache,
    cancelled: &AtomicBool,
) -> Option<String> {
    preview_json_from_snapshot(&cache.snapshot(), cancelled)
}

fn preview_json_from_snapshot(snapshot: &Snapshot, cancelled: &AtomicBool) -> Option<String> {
    let (checked, model) = match compile_native(snapshot) {
        Ok(value) => value,
        Err((stage, message, source)) => {
            let (_, body) = check_error_json(&stage, &message, source.as_ref(), 422);
            return Some(body);
        }
    };
    if cancelled.load(Ordering::Acquire) {
        return None;
    }
    let jobs = match crate::plan::jobs(checked) {
        Ok(jobs) => jobs,
        Err(error) => {
            let (_, body) = check_error_json("compile", &error.message, Some(&error.span), 422);
            return Some(body);
        }
    };
    let mut report = explore::check_bounded(
        model,
        checked,
        &jobs,
        Duration::from_secs(2),
        200_000,
        cancelled,
    );
    if cancelled.load(Ordering::Acquire) {
        return None;
    }
    trace::apply_view_gate(&mut report, checked, false, false);
    Some(report_envelope(
        &report,
        Some(true),
        None,
        false,
        false,
        None,
    ))
}
