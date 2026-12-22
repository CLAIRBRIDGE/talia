use super::{NATIVE, parallel, run};
use serde_json::Value;

const GRID: (&str, &[&str]) = (
    "tests/fixtures/level_disk/grid.tal",
    &[
        "--fingerprint",
        "--property",
        "corner",
        "--property",
        "bounded",
    ],
);
const LIVE: (&str, &[&str]) = ("tests/fixtures/live_cov/determ_fair.tal", &[]);

pub(super) fn full_output(code: Option<i32>, report: &Value) -> Value {
    fn strip(value: &Value) -> Value {
        match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .filter(|(key, _)| {
                        !(key.contains("elapsed")
                            || key.ends_with("_ms")
                            || key.as_str() == "memory_default"
                            || key.as_str() == "optimize")
                    })
                    .map(|(key, value)| (key.clone(), strip(value)))
                    .collect(),
            ),
            Value::Array(items) => Value::Array(items.iter().map(strip).collect()),
            other => other.clone(),
        }
    }
    serde_json::json!({"code": code, "report": strip(report)})
}

#[test]
fn each_native_switch_gives_one_deterministic_output_for_the_same_command() {
    let started = std::time::Instant::now();
    let commands: Vec<Option<&str>> = std::iter::once(None)
        .chain(NATIVE.iter().copied().map(Some))
        .collect();
    let mut failures = Vec::new();
    for (model, extra) in [GRID, LIVE] {
        let outcomes = parallel(&commands, |switch| {
            let mut one: Vec<(&str, String)> = Vec::new();
            for (workers, label) in [
                ("1", "1 worker"),
                ("8", "8 workers"),
                ("8", "8 workers, again"),
            ] {
                let mut args = vec![
                    "--engine",
                    "native",
                    "--deterministic",
                    "--graph",
                    "--workers",
                    workers,
                ];
                args.extend_from_slice(extra);
                if let Some(name) = switch {
                    args.extend(["--disable-opt", name]);
                }
                let (code, report) = run(model, &args);
                let errors: Vec<_> = report["jobs"]
                    .as_array()
                    .map(|jobs| {
                        jobs.iter()
                            .filter(|job| job["actual"] == "ToolError")
                            .count()
                    })
                    .into_iter()
                    .collect();
                assert_eq!(
                    errors,
                    [0],
                    "{model} {switch:?} {label}: a job ended in a tool error: {report}"
                );
                assert!(report["graph"]["states"].is_array(), "no graph: {report}");
                one.push((label, full_output(code, &report).to_string()));
            }
            let base = &one[0].1;
            one.iter()
                .skip(1)
                .filter(|(_, text)| text != base)
                .map(|(label, text)| format!("{label}: {}", first_difference(base, text)))
                .collect::<Vec<_>>()
        });
        for (switch, differences) in commands.iter().zip(outcomes) {
            for difference in differences {
                failures.push(format!(
                    "{model} --deterministic {}: {difference}",
                    switch.map_or("(default)".to_string(), |name| format!(
                        "--disable-opt {name}"
                    ))
                ));
            }
        }
    }
    eprintln!(
        "deterministic_each: {} commands x 2 models x 3 runs in {:.1} s",
        commands.len(),
        started.elapsed().as_secs_f64()
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn first_difference(left: &str, right: &str) -> String {
    let at = left
        .bytes()
        .zip(right.bytes())
        .position(|(a, b)| a != b)
        .unwrap_or_else(|| left.len().min(right.len()));
    let from = at.saturating_sub(80);
    let cut = |text: &str| {
        text.get(from..(at + 120).min(text.len()))
            .unwrap_or("")
            .to_string()
    };
    format!(
        "differs at byte {at}: 1 worker ...{}... against ...{}...",
        cut(left),
        cut(right)
    )
}
