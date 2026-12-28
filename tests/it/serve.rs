use std::{
    io::{BufRead, BufReader, Read, Write},
    net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, TcpStream, UdpSocket},
    process::{Child, Command, Stdio},
    thread,
    time::Duration,
};

#[test]
fn serves_model_over_a_loopback_socket_or_skips_when_binding_is_denied() {
    let probe = match TcpListener::bind((Ipv4Addr::LOCALHOST, 0)) {
        Ok(listener) => listener,
        Err(error) => {
            eprintln!("loopback bind denied: {error}");
            assert!(crate::support::skip_without(
                "a loopback socket",
                false,
                "serves_model_over_a_loopback_socket_or_skips_when_binding_is_denied"
            ));
            return;
        }
    };
    let port = probe.local_addr().unwrap().port();
    drop(probe);
    let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args([
            "serve",
            "examples/public/drafts/simple-execution.tal",
            "--port",
            &port.to_string(),
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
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
        if child.try_wait().unwrap().is_some() {
            break;
        }
        thread::sleep(Duration::from_millis(20));
    }
    let _ = child.kill();
    let output = child.wait_with_output().unwrap();
    let response = response.unwrap_or_else(|| {
        panic!(
            "server did not accept a connection: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    assert!(response.starts_with("HTTP/1.1 200 OK"));
    assert!(response.contains("X-Talia-Protocol: talia-serve-v1"));
    assert!(response.contains("\"format\":\"talia-view-v1\""));
    assert!(response.contains("\"from\":\"Publish\""));
    assert!(response.contains("\"to\":{\"kind\":\"state\",\"name\":\"Observe\"}"));
}

const ENTRY: &str = "examples/public/drafts/simple-execution.tal";

fn address_of_this_machine() -> Option<IpAddr> {
    let socket = UdpSocket::bind((Ipv4Addr::UNSPECIFIED, 0)).ok()?;
    socket.connect((Ipv4Addr::new(192, 0, 2, 1), 9)).ok()?;
    let address = socket.local_addr().ok()?.ip();
    (!address.is_loopback() && !address.is_unspecified()).then_some(address)
}

fn free_port_on(address: IpAddr) -> Option<u16> {
    let listener = TcpListener::bind((address, 0)).ok()?;
    Some(listener.local_addr().ok()?.port())
}

fn serve(arguments: &[&str]) -> (Child, String) {
    serve_model(ENTRY, arguments)
}

fn serve_model(entry: &str, arguments: &[&str]) -> (Child, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["serve", entry])
        .args(arguments)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    BufReader::new(child.stdout.take().unwrap())
        .read_line(&mut line)
        .unwrap();
    (child, line)
}

fn relay(to: SocketAddr) -> u16 {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let port = listener.local_addr().unwrap().port();
    thread::spawn(move || {
        for client in listener.incoming().flatten() {
            let Ok(server) = TcpStream::connect(to) else {
                continue;
            };
            let pairs = [
                (client.try_clone().unwrap(), server.try_clone().unwrap()),
                (server, client),
            ];
            for (mut from, mut into) in pairs {
                thread::spawn(move || {
                    let _ = std::io::copy(&mut from, &mut into);
                    let _ = into.shutdown(std::net::Shutdown::Write);
                });
            }
        }
    });
    port
}

fn stop(mut child: Child) -> String {
    let _ = child.kill();
    String::from_utf8_lossy(&child.wait_with_output().unwrap().stderr).into_owned()
}

fn status(to: SocketAddr, host: &str, origin: Option<&str>) -> String {
    let mut stream = TcpStream::connect(to).unwrap();
    let origin = origin
        .map(|origin| format!("Origin: {origin}\r\n"))
        .unwrap_or_default();
    write!(
        stream,
        "GET /api/model HTTP/1.1\r\nHost: {host}\r\n{origin}\r\n"
    )
    .unwrap();
    let mut text = String::new();
    stream.read_to_string(&mut text).unwrap();
    text.lines().next().unwrap_or_default().to_string()
}

#[test]
fn host_refuses_a_name_a_wildcard_and_garbage() {
    for command in ["serve", "mcp"] {
        for (value, said) in [
            (
                "example.org",
                "needs an IP address of this machine or localhost",
            ),
            ("0.0.0.0", "give the address of one interface"),
            ("::", "give the address of one interface"),
            ("::ffff:0.0.0.0", "give the address of one interface"),
            (
                "255.255.255.255",
                "not the address of one interface of this machine",
            ),
            (
                "ff02::1",
                "not the address of one interface of this machine",
            ),
            (
                "not an address",
                "needs an IP address of this machine or localhost",
            ),
        ] {
            let output = Command::new(env!("CARGO_BIN_EXE_talia"))
                .current_dir(env!("CARGO_MANIFEST_DIR"))
                .args([command, ENTRY, "--host", value])
                .stdin(Stdio::null())
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.code(),
                Some(2),
                "{command} --host {value}: {stderr}"
            );
            assert!(
                stderr.contains(&format!("invalid value '{value}' for '--host <ADDR>'"))
                    && stderr.contains(said),
                "{command} --host {value}: {stderr}"
            );
        }
    }
}

#[test]
fn the_default_address_prints_the_same_line_as_before_and_no_warning() {
    let Some(port) = free_port_on(IpAddr::V4(Ipv4Addr::LOCALHOST)) else {
        assert!(crate::support::skip_without(
            "a loopback socket",
            false,
            "the_default_address_prints_the_same_line_as_before_and_no_warning"
        ));
        return;
    };
    let (child, line) = serve(&["--port", &port.to_string()]);
    let to = SocketAddr::from((Ipv4Addr::LOCALHOST, port));
    let answer = status(to, &format!("localhost:{port}"), None);
    let tunnel = SocketAddr::from((Ipv4Addr::LOCALHOST, relay(to)));
    let through = [
        status(tunnel, &format!("localhost:{}", tunnel.port()), None),
        status(
            tunnel,
            &format!("localhost:{}", tunnel.port()),
            Some(&format!("http://localhost:{}", tunnel.port())),
        ),
        status(
            tunnel,
            &format!("localhost:{}", tunnel.port()),
            Some(&format!("http://localhost:{port}")),
        ),
    ];
    let stderr = stop(child);
    assert_eq!(line, format!("Serving http://127.0.0.1:{port}/\n"));
    assert_eq!(answer, "HTTP/1.1 200 OK");
    assert_eq!(
        through,
        [
            "HTTP/1.1 200 OK",
            "HTTP/1.1 200 OK",
            "HTTP/1.1 403 Forbidden"
        ]
    );
    assert!(!stderr.contains("warning"), "{stderr}");
}

#[test]
fn serves_on_an_address_that_is_not_loopback_with_a_warning_and_only_its_own_host() {
    let test = "serves_on_an_address_that_is_not_loopback_with_a_warning_and_only_its_own_host";
    let address = address_of_this_machine();
    if crate::support::skip_optional(
        "an address of this machine that is not loopback",
        address.is_some(),
        test,
    ) {
        return;
    }
    let address = address.unwrap();
    let Some(port) = free_port_on(address) else {
        assert!(crate::support::skip_optional(
            "a bindable address of this machine that is not loopback",
            false,
            test
        ));
        return;
    };
    let (child, line) = serve(&["--host", &address.to_string(), "--port", &port.to_string()]);
    let to = SocketAddr::new(address, port);
    let answers = [
        status(to, &to.to_string(), None),
        status(to, &to.to_string(), Some(&format!("http://{to}"))),
        status(to, &format!("localhost:{port}"), None),
        status(to, &format!("127.0.0.1:{port}"), None),
        status(to, &format!("evil.example:{port}"), None),
        status(to, &format!("{address}:{}", port.wrapping_add(1)), None),
        status(to, &to.to_string(), Some("http://evil.example")),
    ];
    let tunnel = relay(to);
    let through = status(
        SocketAddr::from((Ipv4Addr::LOCALHOST, tunnel)),
        &format!("localhost:{tunnel}"),
        None,
    );
    let loopback = TcpStream::connect((Ipv4Addr::LOCALHOST, port)).is_ok();
    let stderr = stop(child);
    assert_eq!(line, format!("Serving http://{to}/\n"));
    assert_eq!(answers[..2], ["HTTP/1.1 200 OK", "HTTP/1.1 200 OK"]);
    assert!(
        answers[2..]
            .iter()
            .all(|answer| answer == "HTTP/1.1 403 Forbidden"),
        "{answers:?}"
    );
    assert_eq!(through, "HTTP/1.1 403 Forbidden");
    assert!(!loopback, "the server also listens on loopback");
    assert!(
        stderr.contains(&format!(
            "warning: the workbench has no login: any host that can reach http://{to}/ can read the model"
        )),
        "{stderr}"
    );
}

#[test]
fn serves_on_the_ipv6_loopback_address_with_brackets_and_no_warning() {
    let test = "serves_on_the_ipv6_loopback_address_with_brackets_and_no_warning";
    let address = IpAddr::V6(Ipv6Addr::LOCALHOST);
    let port = free_port_on(address);
    if crate::support::skip_optional("an IPv6 loopback address", port.is_some(), test) {
        return;
    }
    let port = port.unwrap();
    let (child, line) = serve(&["--host", "::1", "--port", &port.to_string()]);
    let to = SocketAddr::new(address, port);
    let answers = [
        status(
            to,
            &format!("[::1]:{port}"),
            Some(&format!("http://[::1]:{port}")),
        ),
        status(to, &format!("[0:0:0:0:0:0:0:1]:{port}"), None),
        status(to, &format!("localhost:{port}"), None),
        status(to, &format!("[::2]:{port}"), None),
    ];
    let stderr = stop(child);
    assert_eq!(line, format!("Serving http://[::1]:{port}/\n"));
    assert_eq!(
        answers,
        [
            "HTTP/1.1 200 OK",
            "HTTP/1.1 200 OK",
            "HTTP/1.1 200 OK",
            "HTTP/1.1 403 Forbidden"
        ]
    );
    assert!(!stderr.contains("warning"), "{stderr}");
}

#[test]
fn a_mapped_loopback_address_binds_the_ipv4_loopback_with_no_warning() {
    let test = "a_mapped_loopback_address_binds_the_ipv4_loopback_with_no_warning";
    let Some(port) = free_port_on(IpAddr::V4(Ipv4Addr::LOCALHOST)) else {
        assert!(crate::support::skip_without(
            "a loopback socket",
            false,
            test
        ));
        return;
    };
    let (child, line) = serve(&["--host", "::ffff:127.0.0.1", "--port", &port.to_string()]);
    let answer = status(
        SocketAddr::from((Ipv4Addr::LOCALHOST, port)),
        &format!("localhost:{port}"),
        None,
    );
    let stderr = stop(child);
    assert_eq!(line, format!("Serving http://127.0.0.1:{port}/\n"));
    assert_eq!(answer, "HTTP/1.1 200 OK");
    assert!(!stderr.contains("warning"), "{stderr}");
}

fn api(to: SocketAddr, path: &str, body: Option<serde_json::Value>) -> serde_json::Value {
    let mut stream = TcpStream::connect(to).unwrap();
    let method = if body.is_some() { "POST" } else { "GET" };
    let body = body.map(|v| v.to_string()).unwrap_or_default();
    write!(stream, "{method} /api/{path} HTTP/1.1\r\nHost: {to}\r\nOrigin: http://{to}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",body.len()).unwrap();
    let mut text = String::new();
    stream.read_to_string(&mut text).unwrap();
    assert!(text.starts_with("HTTP/1.1 200"), "{text}");
    serde_json::from_str(text.split_once("\r\n\r\n").unwrap().1).unwrap()
}

fn with_server(entry: &str, address: IpAddr, test: impl FnOnce(SocketAddr)) {
    let Some(port) = free_port_on(address) else {
        assert!(crate::support::skip_without(
            "a local socket",
            false,
            "with_server"
        ));
        return;
    };
    let (child, line) = serve_model(
        entry,
        &["--host", &address.to_string(), "--port", &port.to_string()],
    );
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let to = SocketAddr::new(address, port);
        assert!(line.contains(&to.to_string()), "{line}");
        test(to);
    }));
    let stderr = stop(child);
    if let Err(error) = result {
        eprintln!("{stderr}");
        std::panic::resume_unwind(error);
    }
}

#[test]
fn qualified_scenarios_listed_by_model_are_selectable() {
    with_server(
        "tests/fixtures/serve-names/model.tal",
        Ipv4Addr::LOCALHOST.into(),
        |to| {
            let model = api(to, "model", None);
            let names = model["scenarios"]
                .as_array()
                .unwrap_or_else(|| panic!("{model}"));
            assert_eq!(names.len(), 2, "{model}");
            assert_ne!(names[0], names[1]);
            for name in names {
                assert!(name.as_str().unwrap().ends_with(".small"), "{name}");
                let report = api(to, "check", Some(serde_json::json!({"scenario":[name]})));
                let jobs = report["jobs"].as_array().unwrap();
                assert!(
                    jobs.iter()
                        .any(|job| job["matched"] == true && job["scenario"] == *name),
                    "{report}"
                );
                assert!(
                    jobs.iter().any(|job| job["reason"] == "not selected"),
                    "{report}"
                );
            }
        },
    );
}

#[test]
fn refinement_over_explicit_host() {
    let address = address_of_this_machine().unwrap_or(Ipv4Addr::LOCALHOST.into());
    with_server(
        "tests/fixtures/refinement-view/lease_lock.tal",
        address,
        |to| {
            let report = api(
                to,
                "check",
                Some(serde_json::json!({"graph":true,"graph_on_server":true})),
            );
            assert_eq!(report["graph_kept"], true, "{report}");
            let answer = api(
                to,
                "refinement",
                Some(serde_json::json!({"instance":"spec_lock","run":report["run"]})),
            );
            assert_eq!(answer["state_count"], 7, "{answer}");
            assert_eq!(answer["groups"].as_array().unwrap().len(), 3);
        },
    );
}

#[test]
fn check_saves_last_run_cache_for_serve_and_respects_no_save_and_edits() {
    let Some(port) = free_port_on(IpAddr::V4(Ipv4Addr::LOCALHOST)) else {
        assert!(crate::support::skip_without(
            "a loopback socket",
            false,
            "check_saves_last_run_cache_for_serve_and_respects_no_save_and_edits"
        ));
        return;
    };
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    let dir =
        std::env::temp_dir().join(format!("talia-serve-cache-{}-{nanos}", std::process::id()));
    let cache_dir = dir.join("cache");
    std::fs::create_dir_all(&dir).unwrap();
    let model = dir.join("door.tal");
    let v1 = "state x: 0..2\ninit { x = 0 }\naction inc {\n  require x < 2\n  next { x' = x + 1 }\n}\nstep { choose { inc } }\ninvariant small { x <= 2 }\nspec main { allow Deadlock }\n";
    std::fs::write(&model, v1).unwrap();

    let kept_status = |port: u16| -> (u16, String, String) {
        let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
            .env("TALIA_RUN_CACHE_DIR", &cache_dir)
            .args([
                "serve",
                model.to_str().unwrap(),
                "--port",
                &port.to_string(),
            ])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut line = String::new();
        BufReader::new(child.stdout.take().unwrap())
            .read_line(&mut line)
            .unwrap();
        assert!(line.contains(&port.to_string()), "{line}");
        let to = SocketAddr::from((Ipv4Addr::LOCALHOST, port));
        let mut stream = TcpStream::connect(to).unwrap();
        let body = r#"{"kept":true,"graph_on_server":true}"#;
        write!(
            stream,
            "POST /api/check HTTP/1.1\r\nHost: {to}\r\nOrigin: http://{to}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        )
        .unwrap();
        let mut response = String::new();
        stream.read_to_string(&mut response).unwrap();
        let stderr = stop(child);
        let code = response
            .lines()
            .next()
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|c| c.parse::<u16>().ok())
            .unwrap_or(0);
        let payload = response
            .split_once("\r\n\r\n")
            .map(|(_, b)| b.to_string())
            .unwrap_or_default();
        (code, payload, stderr)
    };

    // 1. `--no-save` leaves the cache empty.
    let out = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_RUN_CACHE_DIR", &cache_dir)
        .args(["check", "--no-save", model.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let (code, _, _) = kept_status(port);
    assert_eq!(code, 204, "no cached report after --no-save");

    // 2. Normal `talia check` saves to cache; `talia serve` loads it automatically.
    let out = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_RUN_CACHE_DIR", &cache_dir)
        .args(["check", model.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let port2 = free_port_on(IpAddr::V4(Ipv4Addr::LOCALHOST)).unwrap();
    let (code, payload, stderr) = kept_status(port2);
    assert_eq!(code, 200, "serve loads cached check: {payload} / {stderr}");
    assert!(
        stderr.contains("Loaded last check result from cache"),
        "{stderr}"
    );
    let report: serde_json::Value = serde_json::from_str(&payload).unwrap();
    assert_eq!(report["cached"], true, "{report}");
    assert!(
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|j| j["property"] == "small" && j["actual"] == "Holds"),
        "{report}"
    );

    // 3. Editing the model invalidates the cache on the next `talia serve`.
    std::fs::write(&model, v1.replace("0..2", "0..3")).unwrap();
    let port3 = free_port_on(IpAddr::V4(Ipv4Addr::LOCALHOST)).unwrap();
    let (code, _, stderr) = kept_status(port3);
    assert_eq!(code, 204, "stale cache ignored after source edit");
    assert!(!stderr.contains("warning"), "{stderr}");

    std::fs::remove_dir_all(&dir).unwrap();
}
