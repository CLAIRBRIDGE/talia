use super::http::{self, refusal};
use super::*;

const LOOPBACK: &str = "127.0.0.1:4870";

fn refused(local: &str, host: Option<&str>, origin: Option<&str>) -> Option<String> {
    let request = Request {
        method: "GET".into(),
        path: "/api/check".into(),
        host: host.map(str::to_string),
        origin: origin.map(str::to_string),
        body: String::new(),
    };
    refusal(&request, local.parse().unwrap())
}

fn loopback_port(authority: &str) -> Option<u16> {
    http::authority(authority)
        .filter(|(host, name, _)| http::allows(DEFAULT_HOST, host, *name))
        .map(|(_, _, port)| port.unwrap_or(80))
}

#[test]
fn loopback_names_with_or_without_a_port_are_the_only_hosts() {
    for (authority, port) in [
        ("127.0.0.1", Some(80)),
        ("127.0.0.1:4870", Some(4870)),
        ("localhost", Some(80)),
        ("LocalHost:4871", Some(4871)),
        ("[::1]", Some(80)),
        ("[::1]:4870", Some(4870)),
        ("evil.example", None),
        ("evil.example:4870", None),
        ("localhost.evil.example", None),
        ("127.0.0.1.evil.example:4870", None),
        ("[::1]evil", None),
        ("localhost:", None),
        ("localhost:x", None),
        ("localhost:4870/", None),
        ("localhost:99999", None),
        ("", None),
    ] {
        assert_eq!(loopback_port(authority), port, "{authority}");
    }
}

#[test]
fn foreign_hosts_and_foreign_origins_are_refused() {
    let with =
        |_method: &str, host: Option<&str>, origin: Option<&str>| refused(LOOPBACK, host, origin);
    assert_eq!(with("GET", Some("localhost:4870"), None), None);
    assert_eq!(with("POST", Some("127.0.0.1:4870"), None), None);
    assert_eq!(
        with(
            "POST",
            Some("127.0.0.1:4870"),
            Some("http://127.0.0.1:4870")
        ),
        None
    );
    assert_eq!(
        with("POST", Some("localhost:4870"), Some("http://[::1]:4870")),
        None
    );
    assert_eq!(
        with("POST", Some("localhost"), Some("http://localhost")),
        None
    );
    assert!(with("GET", Some("localhost:4870"), Some("http://evil.example")).is_some());
    assert_eq!(
        with("GET", Some("localhost:4870"), Some("http://localhost:4870")),
        None
    );
    assert!(with("GET", Some("evil.example:4870"), None).is_some());
    assert!(with("GET", None, None).is_some());
    for origin in [
        "http://evil.example",
        "http://localhost:4871",
        "https://localhost:4870",
        "null",
        "http://localhost:4870/x",
    ] {
        assert!(
            with("POST", Some("localhost:4870"), Some(origin)).is_some(),
            "{origin}"
        );
    }
}

#[test]
fn the_host_and_origin_must_name_the_bound_address_and_port() {
    let v4 = "192.0.2.10:4870";
    let v6 = "[2001:db8::1]:4870";
    let host = |text: &str| Some(format!("the Host header must be {text}"));
    let loopback = || Some("the Host header must be 127.0.0.1, localhost or [::1]".to_string());
    let origin = || Some("a request from a page of another origin is refused".to_string());
    for (local, host_header, origin_header, refusal) in [
        (LOOPBACK, Some("127.0.0.1:4870"), None, None),
        (
            LOOPBACK,
            Some("localhost:4870"),
            Some("http://localhost:4870"),
            None,
        ),
        (
            LOOPBACK,
            Some("LocalHost:4870"),
            Some("http://[::1]:4870"),
            None,
        ),
        (LOOPBACK, Some("[::1]:4870"), None, None),
        (
            LOOPBACK,
            Some("localhost:8080"),
            Some("http://localhost:8080"),
            None,
        ),
        (
            LOOPBACK,
            Some("127.0.0.1:4871"),
            Some("http://127.0.0.1:4871"),
            None,
        ),
        (LOOPBACK, Some("localhost"), Some("http://localhost"), None),
        (LOOPBACK, Some("localhost"), None, None),
        (
            LOOPBACK,
            Some("localhost:8080"),
            Some("http://localhost:4870"),
            origin(),
        ),
        (
            LOOPBACK,
            Some("localhost:4870"),
            Some("http://localhost"),
            origin(),
        ),
        (LOOPBACK, Some("evil.example:4870"), None, loopback()),
        (
            LOOPBACK,
            Some("127.0.0.1.evil.example:4870"),
            None,
            loopback(),
        ),
        (LOOPBACK, Some("localhost.:4870"), None, loopback()),
        (LOOPBACK, Some("127.0.0.2:4870"), None, loopback()),
        (LOOPBACK, Some("[0:0:0:0:0:0:0:1]:4870"), None, loopback()),
        (LOOPBACK, Some("[::ffff:127.0.0.1]:4870"), None, loopback()),
        (LOOPBACK, Some("192.0.2.10:4870"), None, loopback()),
        (LOOPBACK, None, None, loopback()),
        (
            LOOPBACK,
            Some("localhost:4870"),
            Some("http://evil.example"),
            origin(),
        ),
        (
            LOOPBACK,
            Some("localhost:4870"),
            Some("https://localhost:4870"),
            origin(),
        ),
        (LOOPBACK, Some("localhost:4870"), Some("null"), origin()),
        (
            LOOPBACK,
            Some("localhost:4870"),
            Some("http://localhost:4870.evil.example"),
            origin(),
        ),
        ("127.0.0.2:4870", Some("127.0.0.2:4870"), None, None),
        ("127.0.0.2:4870", Some("localhost:4999"), None, None),
        (v4, Some("192.0.2.10:4870"), None, None),
        (
            v4,
            Some("192.0.2.10:4870"),
            Some("http://192.0.2.10:4870"),
            None,
        ),
        (v4, Some("192.0.2.11:4870"), None, host(v4)),
        (v4, Some("localhost:4870"), None, host(v4)),
        (v4, Some("127.0.0.1:4870"), None, host(v4)),
        (v4, Some("[::1]:4870"), None, host(v4)),
        (v4, Some("evil.example:4870"), None, host(v4)),
        (v4, Some("192.0.2.10:4871"), None, host(v4)),
        (v4, Some("192.0.2.10"), None, host(v4)),
        (
            v4,
            Some("localhost:8080"),
            Some("http://localhost:8080"),
            host(v4),
        ),
        (v4, Some("3221226058:4870"), None, host(v4)),
        (v4, Some("0300.0000.0002.0012:4870"), None, host(v4)),
        (v4, Some("0xc0.0x0.0x2.0xa:4870"), None, host(v4)),
        (v4, Some("0xc000020a:4870"), None, host(v4)),
        (v4, Some("[::ffff:192.0.2.10]:4870"), None, host(v4)),
        (v4, Some("192.0.2.10.:4870"), None, host(v4)),
        (v4, Some("x@192.0.2.10:4870"), None, host(v4)),
        (v4, Some("192.0.2.10 :4870"), None, host(v4)),
        (v4, Some("192.0.2.10:+4870"), None, host(v4)),
        (v4, Some("[fe80::1%eth0]:4870"), None, host(v4)),
        (
            v4,
            Some("192.0.2.10:4870"),
            Some("http://evil.example:4870"),
            origin(),
        ),
        (
            v4,
            Some("192.0.2.10:4870"),
            Some("http://localhost:4870"),
            origin(),
        ),
        (
            v4,
            Some("192.0.2.10:4870"),
            Some("http://192.0.2.10:4871"),
            origin(),
        ),
        (
            v4,
            Some("192.0.2.10:4870"),
            Some("http://192.0.2.10"),
            origin(),
        ),
        (
            v4,
            Some("192.0.2.10:4870"),
            Some("https://192.0.2.10:4870"),
            origin(),
        ),
        (v4, Some("192.0.2.10:4870"), Some("null"), origin()),
        (
            v4,
            Some("192.0.2.10:4870"),
            Some("http://192.0.2.10:4870.evil.example"),
            origin(),
        ),
        (v6, Some("[2001:db8::1]:4870"), None, None),
        (
            v6,
            Some("[2001:DB8::1]:4870"),
            Some("http://[2001:db8:0:0:0:0:0:1]:4870"),
            None,
        ),
        (v6, Some("2001:db8::1:4870"), None, host(v6)),
        (v6, Some("[2001:db8::2]:4870"), None, host(v6)),
        (v6, Some("localhost:4870"), None, host(v6)),
        ("[::1]:4870", Some("[::1]:4870"), None, None),
        ("[::1]:4870", Some("localhost:4870"), None, None),
        ("[::1]:4870", Some("[0:0:0:0:0:0:0:1]:4870"), None, None),
    ] {
        assert_eq!(
            refused(local, host_header, origin_header),
            refusal,
            "bound {local}, Host {host_header:?}, Origin {origin_header:?}"
        );
    }
}

#[test]
fn the_first_host_header_counts_and_an_absolute_target_is_not_a_request() {
    let request = |text: &str| Request::parse(text);
    let local = LOOPBACK.parse().unwrap();
    let good_first =
        request("GET / HTTP/1.1\r\nHost: localhost:4870\r\nHost: evil.example\r\n\r\n").unwrap();
    assert_eq!(refusal(&good_first, local), None);
    let evil_first =
        request("GET / HTTP/1.1\r\nHost: evil.example\r\nHost: localhost:4870\r\n\r\n").unwrap();
    assert!(refusal(&evil_first, local).is_some());
    assert!(request("GET http://evil.example/ HTTP/1.1\r\nHost: localhost:4870\r\n\r\n").is_err());
}

#[test]
fn host_takes_an_address_or_localhost_and_refuses_names_and_wildcards() {
    for (text, address) in [
        ("127.0.0.1", "127.0.0.1"),
        ("localhost", "127.0.0.1"),
        ("LOCALHOST", "127.0.0.1"),
        ("192.0.2.10", "192.0.2.10"),
        ("2001:db8::1", "2001:db8::1"),
        ("[2001:DB8::1]", "2001:db8::1"),
        ("::1", "::1"),
        ("[::1]", "::1"),
        ("::ffff:127.0.0.1", "127.0.0.1"),
        ("[::ffff:127.0.0.1]", "127.0.0.1"),
        ("::ffff:192.0.2.10", "192.0.2.10"),
    ] {
        assert_eq!(parse_host(text), Ok(address.parse().unwrap()), "{text}");
    }
    for text in [
        "example.org",
        "localhost.",
        "192.0.2",
        "[192.0.2.10]",
        "fe80::1%eth0",
        "",
        "0",
        "192.0.2.10:4870",
    ] {
        let error = parse_host(text).unwrap_err();
        assert!(
            error.starts_with("needs an IP address of this machine or localhost"),
            "{text}: {error}"
        );
    }
    for text in [
        "0.0.0.0",
        "::",
        "[::]",
        "::0",
        "0:0:0:0:0:0:0:0",
        "::ffff:0.0.0.0",
        "[::ffff:0.0.0.0]",
    ] {
        let error = parse_host(text).unwrap_err();
        assert_eq!(
            error,
            format!(
                "{text} listens on every interface, so the server cannot tell its own Host from \
                 another; give the address of one interface"
            )
        );
    }
    for text in [
        "255.255.255.255",
        "224.0.0.1",
        "239.1.2.3",
        "ff02::1",
        "[ff02::1]",
        "::ffff:224.0.0.1",
    ] {
        let error = parse_host(text).unwrap_err();
        assert_eq!(
            error,
            format!(
                "{text} is a broadcast or multicast address, not the address of one interface of this \
                 machine"
            )
        );
    }
}

#[test]
fn only_an_address_that_is_not_loopback_gets_the_warning() {
    for local in ["127.0.0.1:4870", "[::1]:4870", "127.0.0.2:4870"] {
        for agent in [false, true] {
            assert_eq!(
                http::exposure_warning(local.parse().unwrap(), agent, Engine::Native),
                None,
                "{local}"
            );
        }
    }
    assert_eq!(
        http::exposure_warning("192.0.2.10:4870".parse().unwrap(), false, Engine::Native)
            .as_deref(),
        Some(
            "warning: the workbench has no login: any host that can reach http://192.0.2.10:4870/ can read the \
             model and the results of its checks, run checks with the CPU and memory of this machine, and make \
             them write their working files to the Talia cache."
        )
    );
    assert_eq!(
        http::exposure_warning("[2001:db8::1]:4870".parse().unwrap(), true, Engine::Tlc).as_deref(),
        Some(
            "warning: the workbench has no login: any host that can reach http://[2001:db8::1]:4870/ can read \
             the model and the results of its checks, run checks with the CPU and memory of this machine, and \
             make them write their working files to the temporary folder, and take the place of the page that \
             the agent sees."
        )
    );
}
