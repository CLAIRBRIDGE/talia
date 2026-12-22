use serde_json::Value;

pub(super) fn with_checked_fingerprint_risk(text: &str, legacy: bool) -> Value {
    let report: Value = serde_json::from_str(text).unwrap();
    let states = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|job| job["states"].as_u64())
        .max()
        .unwrap();
    let warnings = report["warnings"].as_array().unwrap();
    let mut fingerprints = warnings
        .iter()
        .filter(|warning| warning["kind"] == "fingerprint_collision");
    let warning = fingerprints.next().expect("one fingerprint warning");
    assert!(
        fingerprints.next().is_none(),
        "several fingerprint warnings"
    );
    assert_eq!(warning["states"].as_u64(), Some(states));
    let bytes = warning["max_state_bytes"].as_u64().unwrap();
    assert!(bytes > 0);
    let pair_bound = |keys: u64, blocks: u64| {
        keys as f64 * keys.saturating_sub(1) as f64 / 2.0 * blocks as f64 / 2f64.powi(128)
    };
    let blocks = warning["polyval_blocks"].as_u64().unwrap();
    if legacy {
        assert_eq!(warning["fingerprint_algorithm"], "polyval_bytes");
        assert_eq!(blocks, bytes.div_ceil(16) + 1);
    } else {
        assert_eq!(warning["fingerprint_algorithm"], "polyval_fields");
        assert_eq!(blocks, 7, "two short integer fields");
    }
    assert_eq!(
        warning["reference_scope"],
        "fixed_seen_keys_with_observed_dimensions"
    );
    assert_eq!(
        warning["uncovered_risks"],
        serde_json::json!(["first_divergence", "replay"])
    );
    for field in ["examined_keys", "classification_keys", "probability"] {
        assert!(warning.get(field).is_none(), "obsolete field {field}");
    }
    let expected = pair_bound(states, blocks).min(1.0);
    let observed = warning["reference_bound"].as_f64().unwrap();
    assert!((observed - expected).abs() <= expected * 1e-12, "{warning}");
    let message = warning["message"].as_str().unwrap();
    assert!(message.contains(&crate::trace::readable_bound(expected)));
    assert!(message.contains("--exact"));
    report
}
