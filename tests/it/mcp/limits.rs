use super::*;
use serde_json::{Value, json};

fn check(client: &mut Client, id: u64, args: Value) -> Value {
    let result = call(client, id, "check", args);
    assert_eq!(result["isError"], false, "{result}");
    serde_json::from_str(result["content"][0]["text"].as_str().unwrap()).unwrap()
}

#[test]
fn native_check_respects_limits_and_repeats_across_fresh_sessions() {
    let mut previous = None;
    for _ in 0..2 {
        let Some(port) =
            free_port("native_check_respects_limits_and_repeats_across_fresh_sessions")
        else {
            return;
        };
        let mut client = Client::start_on(
            "tests/fixtures/refinement-view/lease_lock_bug.tal",
            &["--port", &port.to_string()],
        );
        client.initialize();
        check(&mut client, 2, json!({}));
        let report = check(&mut client, 3, json!({"deterministic":true}));
        assert!(report.get("cached").is_none());
        assert!(
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|j| j["trace"].is_object()),
            "{report}"
        );
        if let Some(last) = previous {
            assert_eq!(report, last);
        }
        previous = Some(report);
        let limited = check(
            &mut client,
            4,
            json!({"max_states":1, "deterministic":true}),
        );
        assert_eq!(limited["stopped"], "the state budget", "{limited}");
        assert!(
            limited["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|j| j["incomplete"]["states"] == 1),
            "{limited}"
        );
        assert_eq!(
            check(&mut client, 5, json!({"deterministic":true}))["cached"],
            true
        );
        client.finish();
    }
}

#[test]
fn check_rejects_invalid_or_unsupported_search_options() {
    for engine in ["native", "tlc"] {
        let Some(port) = free_port("check_rejects_invalid_or_unsupported_search_options") else {
            return;
        };
        let mut client = Client::start(&["--engine", engine, "--port", &port.to_string()]);
        client.initialize();
        let cases = if engine == "native" {
            vec![
                json!({"max_states":0}),
                json!({"max_states":-1}),
                json!({"max_states":1.5}),
                json!({"max_states":null}),
                json!({"deterministic":1}),
            ]
        } else {
            vec![
                json!({"max_states":1}),
                json!({"deterministic":true}),
                json!({"deterministic":false}),
            ]
        };
        for (i, args) in cases.into_iter().enumerate() {
            let key = args.as_object().unwrap().keys().next().unwrap().clone();
            let result = call(&mut client, i as u64 + 2, "check", args);
            assert_eq!(result["isError"], true, "{result}");
            assert!(
                result["content"][0]["text"]
                    .as_str()
                    .unwrap()
                    .contains(&key),
                "{result}"
            );
        }
        client.finish();
    }
}
