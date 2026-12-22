use super::seen_disk::{Run, results, run};
use serde_json::Value;

const UNSAFE: &str = "tests/fixtures/view_seen_disk/unsafe_pair.tal";
const SAFE_UNKNOWN: &str = "tests/fixtures/view_seen_disk/safe_unknown.tal";
const FORCED: [(&str, &str); 4] = [
    ("--recent-states", "5"),
    ("TALIA_TEST_SPILL_AT_STATES", "60"),
    ("TALIA_TEST_LEVEL_CHUNK", "7"),
    ("TALIA_TEST_SEEN_AT_STATES", "100"),
];

fn first_difference(left: &Value, right: &Value, path: &str) -> String {
    match (left, right) {
        (Value::Object(a), Value::Object(b)) => {
            for (key, value) in a {
                match b.get(key) {
                    Some(other) if other != value => {
                        return first_difference(value, other, &format!("{path}/{key}"));
                    }
                    None => return format!("{path}/{key} only on disk"),
                    _ => {}
                }
            }
            if let Some(key) = b.keys().find(|key| !a.contains_key(*key)) {
                return format!("{path}/{key} only in RAM");
            }
            path.to_string()
        }
        (Value::Array(a), Value::Array(b)) if a.len() == b.len() => {
            for (index, (x, y)) in a.iter().zip(b).enumerate() {
                if x != y {
                    return first_difference(x, y, &format!("{path}/{index}"));
                }
            }
            path.to_string()
        }
        _ => format!("{path}: disk {left} against RAM {right}"),
    }
}

fn moved_and_equal(model: &str, args: &[&str], name: &str, traces: bool) -> (Run, Run) {
    let mut ram_args = args.to_vec();
    ram_args.extend(["--disable-opt", "seen-disk"]);
    let ram = run(model, &ram_args, &[]);
    let disk = run(model, args, &FORCED);
    assert!(
        !disk.events("seen_move").is_empty(),
        "{name}: the seen set did not move"
    );
    assert!(disk.confirmed("candidates") > 0, "{name}: no candidate");
    let (left, right) = (results(&disk, traces), results(&ram, traces));
    if left != right {
        panic!(
            "{name}: the reports differ at {}",
            first_difference(&left, &right, "")
        );
    }
    (ram, disk)
}

fn job(run: &Run) -> &Value {
    &run.report["jobs"][0]
}

fn property<'a>(run: &'a Run, property: &str) -> &'a Value {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job for {property}"))
}

#[test]
fn unsafe_view_witness_is_equal_after_the_seen_move() {
    for workers in ["1", "4", "8"] {
        let name = format!("unsafe_pair, workers {workers}");
        let (ram, disk) = moved_and_equal(UNSAFE, &["--workers", workers], &name, true);
        assert_eq!(job(&ram)["view"]["state"], "proved_unsafe", "{}", job(&ram));
        let witness = &job(&disk)["view"]["witness"];
        assert!(witness.is_object(), "{}", job(&disk));
        assert_eq!(witness, &job(&ram)["view"]["witness"], "{name}");
    }
}

#[test]
fn unproved_safe_view_trace_is_equal_after_the_seen_move() {
    for workers in ["1", "4", "8"] {
        let args = ["--workers", workers, "--unverified-view"];
        let exact = workers == "1";
        let (ram, disk) = moved_and_equal(
            SAFE_UNKNOWN,
            &args,
            &format!("safe_unknown, workers {workers}"),
            exact,
        );
        let (ram, disk) = (property(&ram, "corner"), property(&disk, "corner"));
        assert!(ram["view"]["witness"].is_null(), "{ram}");
        assert!(!ram["trace"].is_null(), "{ram}");
        if exact {
            assert_eq!(disk["trace"], ram["trace"], "workers {workers}");
        } else {
            let length = |job: &Value| job["trace"]["steps"].as_array().map(Vec::len);
            assert_eq!(length(disk), length(ram), "workers {workers}");
        }
    }
}
