use super::*;

pub const DEFAULT_HOST: IpAddr = IpAddr::V4(Ipv4Addr::LOCALHOST);

pub fn run(entry: PathBuf, port: u16) -> Result<(), String> {
    run_with_engine(entry, port, Engine::Native)
}

pub fn run_with_engine(entry: PathBuf, port: u16, engine: Engine) -> Result<(), String> {
    run_with_report(
        entry,
        (DEFAULT_HOST, port),
        engine,
        None,
        (CHECK_TIMEOUT, None),
    )
}

pub fn run_with_report(
    entry: PathBuf,
    (host, port): (IpAddr, u16),
    engine: Engine,
    report: Option<PathBuf>,
    (timeout, memory_mb): (Duration, Option<usize>),
) -> Result<(), String> {
    let mut fields = match &report {
        Some(file) => Some(kept::read_report(file)?),
        None => None,
    };
    let listener = bind(host, port)?;
    let address = listener.local_addr().map_err(|error| error.to_string())?;
    warn_if_exposed(address, false, engine);
    let page = page_url(address);
    println!("Serving {page}");
    let root = crate::mcp::root(None, Some(&entry))
        .or_else(|_| crate::mcp::root(None, None))
        .unwrap_or_else(|_| PathBuf::from("."));
    let app = app_with_limits(vec![entry], engine, timeout, memory_mb);
    let snapshot = app.revisions.snapshot();
    let files = snapshot.files();
    if let (Some(file), Some(fields), false) = (&report, &mut fields, files.is_empty())
        && let Err(why) = kept::check_record(file, fields.remove("sources"), &files)
    {
        eprintln!("warning: {why}");
    }
    app.kept.set_file(report, snapshot.revision);
    let mcp = Arc::new(crate::mcp::Session::new(Arc::clone(&app), page, root, true));
    serve_listener(listener, app, mcp);
    Ok(())
}

#[cfg(test)]
pub(crate) fn app(entry: PathBuf, engine: Engine, memory_mb: Option<usize>) -> Arc<App> {
    app_with_limits(vec![entry], engine, CHECK_TIMEOUT, memory_mb)
}

pub(crate) fn app_without_model(
    entry: Option<PathBuf>,
    engine: Engine,
    memory_limit_mb: Option<usize>,
) -> Arc<App> {
    app_with_limits(
        entry.into_iter().collect(),
        engine,
        CHECK_TIMEOUT,
        memory_limit_mb,
    )
}

fn app_with_limits(
    entries: Vec<PathBuf>,
    engine: Engine,
    timeout: Duration,
    memory_limit_mb: Option<usize>,
) -> Arc<App> {
    Arc::new(App {
        timeout,
        memory_limit_mb,
        revisions: RevisionCache::new(entries),
        engine,
        checking: AtomicBool::new(false),
        walks: Walks::default(),
        views: Views::default(),
        previews: previews::Previews::default(),
        kept: KeptResults::default(),
    })
}

pub(crate) fn serve_listener(listener: TcpListener, app: Arc<App>, mcp: Arc<crate::mcp::Session>) {
    for connection in listener.incoming() {
        let stream = match connection {
            Ok(stream) => stream,
            Err(error) => {
                eprintln!("connection failed: {error}");
                continue;
            }
        };
        let app = Arc::clone(&app);
        let mcp = Arc::clone(&mcp);
        thread::spawn(move || {
            if let Err(error) = serve_stream(stream, app, mcp) {
                eprintln!("request failed: {error}");
            }
        });
    }
}

pub fn parse_host(text: &str) -> Result<IpAddr, String> {
    let text = text.trim();
    if text.eq_ignore_ascii_case("localhost") {
        return Ok(DEFAULT_HOST);
    }
    let address = match text.strip_prefix('[').and_then(|rest| rest.strip_suffix(']')) {
        Some(inner) => inner.parse::<Ipv6Addr>().map(IpAddr::V6),
        None => text.parse::<IpAddr>(),
    }
    .map(|address| address.to_canonical())
    .map_err(|_| {
        "needs an IP address of this machine or localhost; a host name is not taken, because it can stand for \
         several addresses"
            .to_string()
    })?;
    if address.is_unspecified() {
        return Err(format!(
            "{text} listens on every interface, so the server cannot tell its own Host from another; give the \
             address of one interface"
        ));
    }
    if address.is_multicast() || address == IpAddr::V4(Ipv4Addr::BROADCAST) {
        return Err(format!(
            "{text} is a broadcast or multicast address, not the address of one interface of this machine"
        ));
    }
    Ok(address)
}

pub(crate) fn bind(host: IpAddr, port: u16) -> Result<TcpListener, String> {
    let mut last = None;
    for offset in 0..10 {
        let Some(candidate) = port.checked_add(offset) else {
            break;
        };
        match TcpListener::bind(SocketAddr::new(host, candidate)) {
            Ok(listener) => return Ok(listener),
            Err(error) => last = Some(error),
        }
    }
    let foreign = last
        .as_ref()
        .is_some_and(|error| error.kind() == std::io::ErrorKind::AddrNotAvailable);
    Err(format!(
        "cannot bind {host} ports {port} through {}: {}{}",
        port.saturating_add(9),
        last.map(|error| error.to_string())
            .unwrap_or_else(|| "no usable port".into()),
        if foreign {
            "; the address must belong to this machine"
        } else {
            ""
        }
    ))
}

pub(crate) fn page_url(address: SocketAddr) -> String {
    format!("http://{address}/")
}

pub(crate) fn warn_if_exposed(address: SocketAddr, agent: bool, engine: Engine) {
    if let Some(warning) = exposure_warning(address, agent, engine) {
        eprintln!("{warning}");
    }
}

pub(super) fn exposure_warning(address: SocketAddr, agent: bool, engine: Engine) -> Option<String> {
    (!address.ip().is_loopback()).then(|| {
        format!(
            "warning: the workbench has no login: any host that can reach {} can read the model and the \
             results of its checks, run checks with the CPU and memory of this machine, and make them write \
             their working files {}{}.",
            page_url(address),
            if engine == Engine::Tlc {
                "to the temporary folder"
            } else {
                "to the Talia cache"
            },
            if agent {
                ", and take the place of the page that the agent sees"
            } else {
                ""
            }
        )
    })
}

pub(super) fn serve_stream(
    mut stream: TcpStream,
    app: Arc<App>,
    mcp: Arc<crate::mcp::Session>,
) -> Result<(), String> {
    let cache = &app.revisions;
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .map_err(|error| error.to_string())?;
    let request = match read_request(&mut stream).and_then(|head| Request::parse(&head)) {
        Ok(request) => request,
        Err(error) => {
            return write_response(
                &mut stream,
                &Response::fixed(400, "application/json", error_json(&error)),
            );
        }
    };
    let local = stream.local_addr().map_err(|error| error.to_string())?;
    if let Some(reason) = refusal(&request, local) {
        return write_response(
            &mut stream,
            &Response::fixed(403, "application/json", error_json(&reason)),
        );
    }
    let model = if request.path == "/api/model" {
        model_json_from_files(cache)
    } else {
        String::new()
    };
    let response = response_for(&request, &model, app.checking.load(Ordering::Acquire));
    match response.kind {
        ResponseKind::Fixed => write_response(&mut stream, &response),
        ResponseKind::Events => serve_events(&mut stream, cache, &app.views, &app.previews),
        ResponseKind::Check => {
            let (status, body) = app.check_json(&request.body, app.timeout, Asker::Page);
            write_response(
                &mut stream,
                &Response::fixed(status, "application/json", body),
            )
        }
        ResponseKind::StepStart => {
            let (status, body) = match app.walks.for_request(&request.body, true) {
                Ok(walk) => step_start_json(cache, &request.body, &walk),
                Err(error) => error,
            };
            write_response(
                &mut stream,
                &Response::fixed(status, "application/json", body),
            )
        }
        ResponseKind::Grid => {
            let (status, body) = app.grid_json(&request.body);
            write_response(
                &mut stream,
                &Response::fixed(status, "application/json", body),
            )
        }
        ResponseKind::Refinement => {
            let (status, body) = app.refinement_json(&request.body);
            write_response(
                &mut stream,
                &Response::fixed(status, "application/json", body),
            )
        }
        ResponseKind::Graph => {
            let (status, body) = app.graph_json(&request.body);
            write_response(
                &mut stream,
                &Response::fixed(status, "application/json", body),
            )
        }
        ResponseKind::Views => {
            let response = match app.views.report(&request.body) {
                Ok(()) => Response::fixed(200, "application/json", r#"{"ok":true}"#.into()),
                Err(error) => Response::fixed(400, "application/json", error_json(&error)),
            };
            write_response(&mut stream, &response)
        }
        ResponseKind::StepSuccessors => {
            let (status, body) = match app.walks.for_request(&request.body, false) {
                Ok(walk) => step_successors_json(cache, &request.body, &walk),
                Err(error) => error,
            };
            write_response(
                &mut stream,
                &Response::fixed(status, "application/json", body),
            )
        }
        ResponseKind::Mcp => {
            app.views.serve_agent();
            let response = match crate::mcp::handle(&mcp, &request.body) {
                Some(reply) => Response::fixed(200, "application/json", reply),
                None => Response::fixed(202, "application/json", String::new()),
            };
            write_response(&mut stream, &response)
        }
    }
}

pub(super) fn read_request(stream: &mut TcpStream) -> Result<String, String> {
    let mut bytes = Vec::new();
    let mut chunk = [0; 1024];
    while !bytes.windows(4).any(|window| window == b"\r\n\r\n") {
        let read = stream.read(&mut chunk).map_err(|error| error.to_string())?;
        if read == 0 {
            break;
        }
        bytes.extend_from_slice(&chunk[..read]);
        if bytes.len() > 16 * 1024 {
            return Err("request headers exceed 16 KiB".into());
        }
    }
    let header_end = bytes
        .windows(4)
        .position(|window| window == b"\r\n\r\n")
        .map(|index| index + 4)
        .ok_or("request headers are incomplete")?;
    let header = String::from_utf8(bytes[..header_end].to_vec())
        .map_err(|_| "request headers are not UTF-8")?;
    let content_length = header
        .lines()
        .find_map(|line| {
            let (name, value) = line.split_once(':')?;
            name.eq_ignore_ascii_case("content-length")
                .then(|| value.trim().parse::<usize>().ok())
                .flatten()
        })
        .unwrap_or(0);
    if content_length > 1024 * 1024 {
        return Err("request body exceeds 1 MiB".into());
    }
    while bytes.len() < header_end + content_length {
        let read = stream.read(&mut chunk).map_err(|error| error.to_string())?;
        if read == 0 {
            return Err("request body is incomplete".into());
        }
        bytes.extend_from_slice(&chunk[..read]);
    }
    bytes.truncate(header_end + content_length);
    String::from_utf8(bytes).map_err(|_| "request headers are not UTF-8".into())
}

pub(super) fn refusal(request: &Request, local: SocketAddr) -> Option<String> {
    let bound = local.ip().to_canonical();
    let loopback = bound.is_loopback();
    let named = |text: &str| {
        authority(text)
            .filter(|(host, name, _)| allows(bound, host, *name))
            .map(|(_, _, port)| port.unwrap_or(80))
    };
    let Some(port) = request
        .host
        .as_deref()
        .and_then(named)
        .filter(|port| loopback || *port == local.port())
    else {
        return Some(if loopback {
            "the Host header must be 127.0.0.1, localhost or [::1]".into()
        } else {
            format!("the Host header must be {local}")
        });
    };
    if let Some(origin) = &request.origin
        && origin.trim().strip_prefix("http://").and_then(named) != Some(port)
    {
        return Some("a request from a page of another origin is refused".into());
    }
    None
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Name {
    Localhost,
    Ip(IpAddr),
}

pub(super) fn authority(text: &str) -> Option<(String, Name, Option<u16>)> {
    let text = text.trim().to_ascii_lowercase();
    let (host, name, port) = match text.strip_prefix('[') {
        Some(inner) => {
            let (address, port) = inner.split_once(']')?;
            let host = &text[..address.len() + 2];
            (host, Name::Ip(IpAddr::V6(address.parse().ok()?)), port)
        }
        None => {
            let (host, port) = text.split_at(text.find(':').unwrap_or(text.len()));
            let name = match host {
                "localhost" => Name::Localhost,
                _ => Name::Ip(IpAddr::V4(host.parse().ok()?)),
            };
            (host, name, port)
        }
    };
    let host = host.to_string();
    if port.is_empty() {
        return Some((host, name, None));
    }
    let digits = port.strip_prefix(':')?;
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    Some((host, name, Some(digits.parse().ok()?)))
}

pub(super) fn allows(bound: IpAddr, host: &str, name: Name) -> bool {
    name == Name::Ip(bound)
        || (bound.is_loopback() && matches!(host, "127.0.0.1" | "localhost" | "[::1]"))
}

pub(super) fn response_for(request: &Request, model_json: &str, busy: bool) -> Response {
    match (request.method.as_str(), request.path.as_str()) {
        ("GET", "/") => Response::fixed(200, "text/html; charset=utf-8", UI.into()),
        ("GET", "/api/model") => Response::fixed(200, "application/json", model_json.into()),
        ("GET", "/api/events") => Response::control(ResponseKind::Events),
        ("POST", "/api/check") if busy => busy_response(),
        ("POST", "/api/check") => Response::control(ResponseKind::Check),
        ("POST", "/api/step/start") => Response::control(ResponseKind::StepStart),
        ("POST", "/api/step/successors") => Response::control(ResponseKind::StepSuccessors),
        ("POST", "/api/views") => Response::control(ResponseKind::Views),
        ("POST", "/api/grid") => Response::control(ResponseKind::Grid),
        ("POST", "/api/refinement") => Response::control(ResponseKind::Refinement),
        ("POST", "/api/graph") => Response::control(ResponseKind::Graph),
        ("POST", "/api/layout") => Response::fixed(
            200,
            "text/plain; charset=utf-8",
            crate::view::diagram_layout::layout(&request.body),
        ),
        ("POST", "/mcp") => Response::control(ResponseKind::Mcp),
        (_, "/mcp") => Response::method_not_allowed(Some("POST")),
        (
            _,
            "/"
            | "/api/model"
            | "/api/events"
            | "/api/check"
            | "/api/step/start"
            | "/api/step/successors"
            | "/api/views"
            | "/api/grid"
            | "/api/refinement"
            | "/api/graph"
            | "/api/layout",
        ) => Response::method_not_allowed(None),
        _ => Response::fixed(404, "application/json", error_json("not found")),
    }
}

pub(super) fn busy_response() -> Response {
    #[derive(Serialize)]
    struct Busy<'a> {
        protocol: &'static str,
        format: &'static str,
        busy: bool,
        jobs: [(); 0],
        warnings: [(); 0],
        diagnostics: [Diagnostic<'a>; 1],
    }
    Response::fixed(
        409,
        "application/json",
        json(&Busy {
            protocol: PROTOCOL,
            format: "talia-check-v1",
            busy: true,
            jobs: [],
            warnings: [],
            diagnostics: [diagnostic("check", "a check is already running", None)],
        }),
    )
}

pub(super) fn error_json(message: &str) -> String {
    #[derive(Serialize)]
    struct Error<'a> {
        protocol: &'static str,
        diagnostics: [Diagnostic<'a>; 1],
    }
    json(&Error {
        protocol: PROTOCOL,
        diagnostics: [diagnostic("request", message, None)],
    })
}

pub(super) fn write_response(stream: &mut TcpStream, response: &Response) -> Result<(), String> {
    let allow = response
        .allow
        .map_or(String::new(), |allow| format!("Allow: {allow}\r\n"));
    let head = format!(
        "HTTP/1.1 {} {}\r\nContent-Type: {}\r\nContent-Length: {}\r\n{allow}Cache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\nX-Talia-Protocol: {}\r\nConnection: close\r\n\r\n",
        response.status,
        reason(response.status),
        response.content_type,
        response.body.len(),
        PROTOCOL
    );
    stream
        .write_all(head.as_bytes())
        .and_then(|_| stream.write_all(response.body.as_bytes()))
        .map_err(|error| error.to_string())
}

pub(super) fn reason(status: u16) -> &'static str {
    match status {
        200 => "OK",
        202 => "Accepted",
        204 => "No Content",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        409 => "Conflict",
        422 => "Unprocessable Content",
        _ => "Internal Server Error",
    }
}
