use std::{
    io::{BufRead, BufReader, Read, Write},
    net::{Ipv4Addr, TcpListener, TcpStream},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    thread,
    time::Duration,
};

const ENTRY: &str = "examples/public/drafts/simple-execution.tal";

struct Client {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Client {
    fn start(extra: &[&str]) -> Self {
        Self::start_on(ENTRY, extra)
    }

    fn start_on(entry: &str, extra: &[&str]) -> Self {
        Self::start_in(
            env!("CARGO_MANIFEST_DIR").as_ref(),
            &[&[entry], extra].concat(),
        )
    }

    fn start_in(folder: &std::path::Path, arguments: &[&str]) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
            .current_dir(folder)
            .arg("mcp")
            .args(arguments)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        Self {
            child,
            input,
            output,
        }
    }

    fn send(&mut self, message: &str) {
        writeln!(self.input, "{message}").unwrap();
        self.input.flush().unwrap();
    }

    fn read(&mut self) -> serde_json::Value {
        let mut line = String::new();
        self.output.read_line(&mut line).unwrap();
        assert!(!line.is_empty(), "talia mcp closed its output");
        let message: serde_json::Value = serde_json::from_str(&line)
            .unwrap_or_else(|error| panic!("not one JSON message ({error}): {line}"));
        assert_eq!(message["jsonrpc"], "2.0", "{line}");
        message
    }

    fn initialize(&mut self) {
        self.send(
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"test","version":"0"}}}"#,
        );
        let reply = self.read();
        assert_eq!(reply["id"], 1);
        assert_eq!(reply["result"]["protocolVersion"], "2025-06-18");
        self.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
    }

    fn finish(mut self) -> String {
        drop(self.input);
        let mut rest = String::new();
        self.output.read_to_string(&mut rest).unwrap();
        assert!(rest.is_empty(), "output after the last reply: {rest}");
        let output = self.child.wait_with_output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(output.status.success(), "{stderr}");
        stderr
    }
}

fn free_port(test: &str) -> Option<u16> {
    match TcpListener::bind((Ipv4Addr::LOCALHOST, 0)) {
        Ok(listener) => Some(listener.local_addr().unwrap().port()),
        Err(error) => {
            eprintln!("loopback bind denied: {error}");
            assert!(crate::support::skip_without(
                "a loopback socket",
                false,
                test
            ));
            None
        }
    }
}

#[test]
fn answers_tools_over_standard_input_and_output_or_skips_when_binding_is_denied() {
    let Some(port) =
        free_port("answers_tools_over_standard_input_and_output_or_skips_when_binding_is_denied")
    else {
        return;
    };
    let mut client = Client::start(&["--port", &port.to_string()]);
    client.initialize();
    client.send(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#);
    let listed = client.read();
    assert_eq!(listed["id"], 2);
    assert_eq!(listed["result"]["tools"][1]["name"], "check");
    client.send(
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"check","arguments":{"scenario":["two_workers"]}}}"#,
    );
    let checked = client.read();
    assert_eq!(checked["id"], 3);
    assert_eq!(checked["result"]["isError"], false, "{checked}");
    let report: serde_json::Value =
        serde_json::from_str(checked["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(report["format"], "talia-check-v1");
    assert!(
        report["jobs"]
            .as_array()
            .is_some_and(|jobs| !jobs.is_empty())
    );
    client.finish();
}

#[test]
fn serves_the_page_on_the_same_session_or_skips_when_binding_is_denied() {
    let Some(port) =
        free_port("serves_the_page_on_the_same_session_or_skips_when_binding_is_denied")
    else {
        return;
    };
    let mut client = Client::start(&["--port", &port.to_string()]);
    client.initialize();
    let mut response = None;
    for _ in 0..100 {
        if let Ok(mut stream) = TcpStream::connect((Ipv4Addr::LOCALHOST, port)) {
            stream
                .write_all(b"GET /api/model HTTP/1.1\r\nHost: localhost\r\n\r\n")
                .unwrap();
            let mut text = String::new();
            stream.read_to_string(&mut text).unwrap();
            response = Some(text);
            break;
        }
        thread::sleep(Duration::from_millis(20));
    }
    let response = response.expect("the page port accepts a connection");
    assert!(response.starts_with("HTTP/1.1 200 OK"), "{response}");
    assert!(response.contains("\"format\":\"talia-view-v1\""));
    client.send(
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"page","arguments":{}}}"#,
    );
    let page = client.read();
    assert_eq!(
        page["result"]["content"][0]["text"],
        format!("{{\"url\":\"http://127.0.0.1:{port}/\"}}")
    );
    let stderr = client.finish();
    assert!(
        stderr.contains(&format!("Serving http://127.0.0.1:{port}/")),
        "{stderr}"
    );
}

fn http(port: u16, request: &str) -> String {
    let mut stream = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    stream.write_all(request.as_bytes()).unwrap();
    let mut text = String::new();
    stream.read_to_string(&mut text).unwrap();
    text
}

#[test]
fn shows_a_view_on_an_open_page_or_skips_when_binding_is_denied() {
    let Some(port) = free_port("shows_a_view_on_an_open_page_or_skips_when_binding_is_denied")
    else {
        return;
    };
    let mut client = Client::start(&["--port", &port.to_string()]);
    client.initialize();
    let mut events = None;
    for _ in 0..100 {
        if let Ok(stream) = TcpStream::connect((Ipv4Addr::LOCALHOST, port)) {
            events = Some(stream);
            break;
        }
        thread::sleep(Duration::from_millis(20));
    }
    let mut events = events.expect("the page port accepts a connection");
    events
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    events
        .write_all(b"GET /api/events HTTP/1.1\r\nHost: localhost\r\n\r\n")
        .unwrap();
    let mut events = BufReader::new(events);
    let mut line = String::new();
    while !line.starts_with("event: page") {
        line.clear();
        events.read_line(&mut line).unwrap();
        assert!(!line.is_empty(), "the event stream closed");
    }
    line.clear();
    events.read_line(&mut line).unwrap();
    assert_eq!(line.trim_end(), r#"data: {"agent":true,"id":1}"#);
    client.send(
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"show_view","arguments":{"kind":"sequence"}}}"#,
    );
    while !line.starts_with("event: view") {
        line.clear();
        events.read_line(&mut line).unwrap();
        assert!(!line.is_empty(), "the event stream closed");
    }
    line.clear();
    events.read_line(&mut line).unwrap();
    assert_eq!(
        line.trim_end(),
        r#"data: {"action":"show","view":{"kind":"sequence"}}"#
    );
    let body = r#"{"page":1,"shown":[{"id":1,"kind":"sequence"}]}"#;
    let posted = http(
        port,
        &format!(
            "POST /api/views HTTP/1.1\r\nHost: localhost\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        ),
    );
    assert!(posted.starts_with("HTTP/1.1 200 OK"), "{posted}");
    let shown = client.read();
    assert_eq!(shown["id"], 2);
    assert_eq!(shown["result"]["isError"], false, "{shown}");
    assert_eq!(shown["result"]["content"][0]["text"], body);
    client.finish();
}

fn fingerprint_warnings(report: &serde_json::Value) -> usize {
    let warnings = report["warnings"].as_array().unwrap().iter();
    warnings
        .filter(|warning| warning["kind"] == "fingerprint_collision")
        .count()
}

fn page_check(port: u16, body: &str) -> serde_json::Value {
    let mut response = None;
    for _ in 0..100 {
        if TcpStream::connect((Ipv4Addr::LOCALHOST, port)).is_ok() {
            response = Some(http(
                port,
                &format!(
                    "POST /api/check HTTP/1.1\r\nHost: localhost\r\nContent-Length: {}\r\n\r\n{body}",
                    body.len()
                ),
            ));
            break;
        }
        thread::sleep(Duration::from_millis(20));
    }
    let response = response.expect("the page port accepts a connection");
    assert!(response.starts_with("HTTP/1.1 200 OK"), "{response}");
    let (_, json) = response.split_once("\r\n\r\n").unwrap();
    serde_json::from_str(json).unwrap()
}

#[test]
fn the_agent_takes_fingerprints_and_the_page_stays_exact_or_skips_when_binding_is_denied() {
    let test =
        "the_agent_takes_fingerprints_and_the_page_stays_exact_or_skips_when_binding_is_denied";
    let Some(port) = free_port(test) else {
        return;
    };
    let entry = "tests/fixtures/contracts/bool_reflexive.tal";
    let mut client = Client::start_on(entry, &["--port", &port.to_string()]);
    client.initialize();
    client.send(
        r#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"check","arguments":{}}}"#,
    );
    let checked = client.read();
    assert_eq!(checked["result"]["isError"], false, "{checked}");
    let agent: serde_json::Value =
        serde_json::from_str(checked["result"]["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(fingerprint_warnings(&agent), 1, "{agent}");
    let shown = page_check(port, r#"{"kept":true}"#);
    assert_eq!(shown["cached"], true, "{shown}");
    assert_eq!(fingerprint_warnings(&shown), 1, "{shown}");
    let page = page_check(port, "{}");
    assert!(page.get("cached").is_none(), "{page}");
    assert_eq!(fingerprint_warnings(&page), 0, "{page}");
    assert_eq!(page["jobs"], agent["jobs"]);
    client.finish();
}

fn call(
    client: &mut Client,
    id: u64,
    name: &str,
    arguments: serde_json::Value,
) -> serde_json::Value {
    let request = serde_json::json!({
        "jsonrpc": "2.0", "id": id, "method": "tools/call",
        "params": { "name": name, "arguments": arguments },
    });
    client.send(&request.to_string());
    let reply = client.read();
    assert_eq!(reply["id"], id);
    reply["result"].clone()
}

fn fixture(name: &str) -> serde_json::Value {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/mcp")
        .join(name);
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

#[test]
fn a_session_on_a_model_gives_the_old_answers_or_skips_when_binding_is_denied() {
    let Some(port) =
        free_port("a_session_on_a_model_gives_the_old_answers_or_skips_when_binding_is_denied")
    else {
        return;
    };
    let mut client = Client::start(&["--port", &port.to_string()]);
    client.initialize();
    client.send(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#);
    let tools = client.read()["result"]["tools"].as_array().unwrap().clone();
    assert_eq!(
        tools[..10],
        fixture("tools-before-open.json").as_array().unwrap()[..]
    );
    let names: Vec<&str> = tools[10..]
        .iter()
        .map(|tool| tool["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["open", "select_trace", "focus_step"]);
    assert_eq!(
        call(&mut client, 3, "model", serde_json::json!({})),
        fixture("model-simple-execution.json")
    );
    client.finish();
}

const OPEN_MODEL: &str = "state count: 0..3\ninit { count = 0 }\naction tick {\n  require count < 3\n  \
     next { count' = count + 1 }\n}\nstep { choose { tick } }\ninvariant small { count <= 1 }\n\
     spec main { allow Deadlock }\n";

#[test]
fn opens_a_model_without_one_at_start_and_the_page_reloads_or_skips_when_binding_is_denied() {
    let Some(port) = free_port(
        "opens_a_model_without_one_at_start_and_the_page_reloads_or_skips_when_binding_is_denied",
    ) else {
        return;
    };
    let folder = std::env::temp_dir().join(format!("talia-it-mcp-open-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("first.tal"), OPEN_MODEL).unwrap();
    std::fs::write(
        folder.join("second.tal"),
        OPEN_MODEL.replace("small", "tiny"),
    )
    .unwrap();
    let mut client = Client::start_in(&folder, &["--port", &port.to_string()]);
    client.initialize();
    let none = call(&mut client, 2, "model", serde_json::json!({}));
    assert_eq!(none["isError"], true);
    assert!(
        none["content"][0]["text"]
            .as_str()
            .unwrap()
            .starts_with("No model is open"),
        "{none}"
    );
    let opened = call(
        &mut client,
        3,
        "open",
        serde_json::json!({ "path": "first.tal" }),
    );
    assert_eq!(opened["isError"], false, "{opened}");
    let outside = call(
        &mut client,
        4,
        "open",
        serde_json::json!({ "path": "../first.tal" }),
    );
    assert_eq!(outside["isError"], true, "{outside}");
    let mut stream = None;
    for _ in 0..100 {
        if let Ok(connected) = TcpStream::connect((Ipv4Addr::LOCALHOST, port)) {
            stream = Some(connected);
            break;
        }
        thread::sleep(Duration::from_millis(20));
    }
    let mut stream = stream.expect("the page port accepts a connection");
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    stream
        .write_all(b"GET /api/events HTTP/1.1\r\nHost: localhost\r\n\r\n")
        .unwrap();
    let mut events = BufReader::new(stream);
    let mut line = String::new();
    while !line.starts_with("event: page") {
        line.clear();
        events.read_line(&mut line).unwrap();
    }
    let switched = call(
        &mut client,
        5,
        "open",
        serde_json::json!({ "path": "second.tal" }),
    );
    assert_eq!(switched["isError"], false, "{switched}");
    assert!(
        switched["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("\"tiny\""),
        "{switched}"
    );
    let mut seen = String::new();
    for _ in 0..200 {
        line.clear();
        if events.read_line(&mut line).unwrap() == 0 {
            break;
        }
        seen.push_str(&line);
        if seen.contains("event: opened\n") && line.starts_with("data: ") {
            break;
        }
    }
    assert!(
        seen.contains("event: opened\ndata: {\"protocol\":\"talia-serve-v1\",\"sources\":[\""),
        "{seen}"
    );
    assert!(seen.contains("second.tal"), "{seen}");
    client.finish();
    let _ = std::fs::remove_dir_all(folder);
}

#[test]
fn serves_the_page_on_the_address_of_host_or_skips_without_ipv6() {
    let test = "serves_the_page_on_the_address_of_host_or_skips_without_ipv6";
    let port = std::net::TcpListener::bind((std::net::Ipv6Addr::LOCALHOST, 0))
        .ok()
        .map(|listener| listener.local_addr().unwrap().port());
    if crate::support::skip_optional("an IPv6 loopback address", port.is_some(), test) {
        return;
    }
    let port = port.unwrap();
    let mut client = Client::start(&["--host", "::1", "--port", &port.to_string()]);
    client.initialize();
    let page = call(&mut client, 2, "page", serde_json::json!({}));
    assert_eq!(
        page["content"][0]["text"],
        format!("{{\"url\":\"http://[::1]:{port}/\"}}")
    );
    let mut stream = TcpStream::connect((std::net::Ipv6Addr::LOCALHOST, port)).unwrap();
    write!(
        stream,
        "GET /api/model HTTP/1.1\r\nHost: [::1]:{port}\r\n\r\n"
    )
    .unwrap();
    let mut answer = String::new();
    stream.read_to_string(&mut answer).unwrap();
    assert!(answer.starts_with("HTTP/1.1 200 OK"), "{answer}");
    let stderr = client.finish();
    assert!(
        stderr.contains(&format!("Serving http://[::1]:{port}/")),
        "{stderr}"
    );
    assert!(!stderr.contains("warning"), "{stderr}");
}

#[test]
fn serves_mcp_over_http_on_talia_serve_or_skips_when_binding_is_denied() {
    let Some(port) =
        free_port("serves_mcp_over_http_on_talia_serve_or_skips_when_binding_is_denied")
    else {
        return;
    };
    let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["serve", ENTRY, "--port", &port.to_string()])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    BufReader::new(child.stdout.take().unwrap())
        .read_line(&mut line)
        .unwrap();
    assert_eq!(line, format!("Serving http://127.0.0.1:{port}/\n"));

    let mut events = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).unwrap();
    events
        .set_read_timeout(Some(Duration::from_secs(10)))
        .unwrap();
    events
        .write_all(b"GET /api/events HTTP/1.1\r\nHost: localhost\r\n\r\n")
        .unwrap();
    let mut events = BufReader::new(events);
    let mut event_line = String::new();
    while !event_line.starts_with("event: page") {
        event_line.clear();
        events.read_line(&mut event_line).unwrap();
        assert!(!event_line.is_empty(), "the event stream closed");
    }
    event_line.clear();
    events.read_line(&mut event_line).unwrap();
    assert_eq!(event_line.trim_end(), r#"data: {"agent":false,"id":1}"#);

    let get_mcp = http(port, "GET /mcp HTTP/1.1\r\nHost: localhost\r\n\r\n");
    assert!(
        get_mcp.starts_with("HTTP/1.1 405 Method Not Allowed"),
        "{get_mcp}"
    );
    assert!(get_mcp.contains("Allow: POST\r\n"), "{get_mcp}");

    let bad_origin = http(
        port,
        "POST /mcp HTTP/1.1\r\nHost: localhost\r\nOrigin: http://evil.example\r\nContent-Length: 2\r\n\r\n{}",
    );
    assert!(
        bad_origin.starts_with("HTTP/1.1 403 Forbidden"),
        "{bad_origin}"
    );

    let post_mcp = |body: &str| {
        http(
            port,
            &format!(
                "POST /mcp HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
                body.len()
            ),
        )
    };

    let init = post_mcp(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"http-test","version":"0"}}}"#,
    );
    assert!(init.starts_with("HTTP/1.1 200 OK"), "{init}");
    let init_json: serde_json::Value =
        serde_json::from_str(init.split_once("\r\n\r\n").unwrap().1).unwrap();
    assert_eq!(init_json["jsonrpc"], "2.0");
    assert_eq!(init_json["id"], 1);
    assert_eq!(init_json["result"]["protocolVersion"], "2025-06-18");
    assert!(
        init_json["result"]["instructions"]
            .as_str()
            .unwrap()
            .contains(&format!("http://127.0.0.1:{port}/"))
    );

    loop {
        event_line.clear();
        events.read_line(&mut event_line).unwrap();
        assert!(!event_line.is_empty(), "the event stream closed");
        if event_line.trim_end() == r#"data: {"agent":true,"id":1}"# {
            break;
        }
    }

    let notify = post_mcp(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
    assert!(notify.starts_with("HTTP/1.1 202 Accepted"), "{notify}");
    assert_eq!(notify.split_once("\r\n\r\n").unwrap().1, "");

    let listed = post_mcp(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#);
    assert!(listed.starts_with("HTTP/1.1 200 OK"), "{listed}");
    let listed_json: serde_json::Value =
        serde_json::from_str(listed.split_once("\r\n\r\n").unwrap().1).unwrap();
    assert_eq!(listed_json["result"]["tools"][0]["name"], "model");
    assert_eq!(listed_json["result"]["tools"][1]["name"], "check");

    let checked = post_mcp(
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"check","arguments":{"scenario":["two_workers"]}}}"#,
    );
    assert!(checked.starts_with("HTTP/1.1 200 OK"), "{checked}");
    let checked_json: serde_json::Value =
        serde_json::from_str(checked.split_once("\r\n\r\n").unwrap().1).unwrap();
    assert_eq!(checked_json["result"]["isError"], false, "{checked_json}");
    let report: serde_json::Value = serde_json::from_str(
        checked_json["result"]["content"][0]["text"]
            .as_str()
            .unwrap(),
    )
    .unwrap();
    assert_eq!(report["format"], "talia-check-v1");

    let show_thread = thread::spawn(move || {
        let body = r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"show_view","arguments":{"kind":"sequence"}}}"#;
        http(
            port,
            &format!(
                "POST /mcp HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
                body.len()
            ),
        )
    });
    while !event_line.starts_with("event: view") {
        event_line.clear();
        events.read_line(&mut event_line).unwrap();
        assert!(!event_line.is_empty(), "the event stream closed");
    }
    event_line.clear();
    events.read_line(&mut event_line).unwrap();
    assert_eq!(
        event_line.trim_end(),
        r#"data: {"action":"show","view":{"kind":"sequence"}}"#
    );
    let view_body = r#"{"page":1,"shown":[{"id":1,"kind":"sequence"}]}"#;
    let posted = http(
        port,
        &format!(
            "POST /api/views HTTP/1.1\r\nHost: localhost\r\nContent-Length: {}\r\n\r\n{view_body}",
            view_body.len()
        ),
    );
    assert!(posted.starts_with("HTTP/1.1 200 OK"), "{posted}");
    let shown = show_thread.join().unwrap();
    assert!(shown.starts_with("HTTP/1.1 200 OK"), "{shown}");
    let shown_json: serde_json::Value =
        serde_json::from_str(shown.split_once("\r\n\r\n").unwrap().1).unwrap();
    assert_eq!(shown_json["result"]["isError"], false, "{shown_json}");
    assert_eq!(shown_json["result"]["content"][0]["text"], view_body);

    let _ = child.kill();
    let _ = child.wait();
}

mod limits;
