use super::*;
use crate::view::layout_order;
use serde_json::{Value, json};
use std::collections::BTreeSet;

const KNOWN_LEAN: &str = include_str!("../../../../fixtures/layout/known-lean-route.tsv");

fn known_for(name: &str) -> BTreeSet<String> {
    KNOWN_LEAN
        .lines()
        .filter(|l| l.starts_with(&format!("{name}\t")))
        .map(str::to_string)
        .collect()
}

fn layout_check(bin: &Path, record: &Path) -> Ran {
    let ran = run_cpu_limited(
        Command::new(bin).arg("--layout").arg(record),
        Duration::from_secs(60),
    );
    assert!(
        ran.stdout.starts_with("format\ttalia-layout-check\t1\n"),
        "talia-ref is older than this tree: rebuild it with scripts/lean/build_talia_ref.sh ({} does not know --layout and answered: {}{})",
        bin.display(),
        ran.stdout.lines().next().unwrap_or(""),
        ran.stderr.lines().next().unwrap_or("")
    );
    ran
}

#[test]
fn the_lean_checker_reads_every_layout_record_and_finds_what_the_order_and_route_tests_find() {
    let test =
        "the_lean_checker_reads_every_layout_record_and_finds_what_the_order_and_route_tests_find";
    let Some(bin) = reference_for(test) else {
        return;
    };
    let folder = out_folder("layout");
    let mut failures = Vec::new();
    for (k, (name, input)) in layout_order::inputs().into_iter().enumerate() {
        let record = talia::view::diagram_layout::record(input);
        let path = folder.join(format!("{k}.json"));
        std::fs::write(&path, &record).unwrap();
        let ran = layout_check(&bin, &path);
        let mut lines = ran.stdout.lines();
        if !ran.success || lines.next() != Some("format\ttalia-layout-check\t1") {
            failures.push(format!(
                "{name}: talia-ref --layout: {}{}",
                ran.stdout, ran.stderr
            ));
            continue;
        }
        let mut lean = BTreeSet::new();
        let mut route = BTreeSet::new();
        for line in lines {
            let kind = line.split('\t').next().unwrap_or("");
            match kind {
                _ if line.ends_with("\tyes") => {}
                "dropped" | "count" | "swap" | "minimum" => {
                    lean.insert(line.replace('\t', " "));
                }
                _ => {
                    route.insert(format!("{name}\t{}", line.replace('\t', " ")));
                }
            }
        }
        let known = known_for(name);
        if route != known {
            failures.push(format!(
                "{name}: the Lean route checks {route:?}, the known list {known:?}"
            ));
        }
        let order = layout_order::order_of(&record);
        let rust: BTreeSet<String> = layout_order::findings(&order)
            .into_iter()
            .chain(layout_order::dropped(&record))
            .collect();
        if lean != rust {
            failures.push(format!("{name}: Lean {lean:?}, the Rust test {rust:?}"));
        }
    }
    talia::test_tools::ran_child("talia-ref", &bin);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn the_lean_checker_finds_a_broken_route_property_in_a_changed_record() {
    let test = "the_lean_checker_finds_a_broken_route_property_in_a_changed_record";
    let Some(bin) = reference_for(test) else {
        return;
    };
    let folder = out_folder("layout-route");
    let (name, input) = layout_order::inputs()[0];
    let base: Value = serde_json::from_str(&talia::view::diagram_layout::record(input)).unwrap();
    let near = json!([[1500, 910], [3200, 910]]);
    type Change = fn(&mut Value, &Value);
    let cases: [(&str, Change, Option<&str>, Option<&str>); 10] = [
        ("unchanged", |_, _| {}, Some("routed\tyes"), None),
        (
            "a slanted run",
            |v, _| v["arrows"][2]["points"][1] = json!([3248, 907]),
            Some("slanted\t2"),
            None,
        ),
        (
            "an arrow through the label of another",
            |v, _| v["arrows"][1]["label"] = json!([2200, 850, 2500, 950]),
            Some("through-label\t2\t1"),
            None,
        ),
        (
            "a route that starts away from its state",
            |v, near| v["arrows"][1]["points"] = near.clone(),
            None,
            Some("refused\troutes"),
        ),
        (
            "a record whose repair did not finish, which is a fault of the engine",
            |v, _| v["unrepaired"] = json!(2),
            Some("unrepaired\t2"),
            None,
        ),
        (
            "a forward arrow that leaves on the near side",
            |v, _| {
                v["arrows"][2]["out"]["side"] = json!("l");
                v["arrows"][2]["points"][0] = json!([600, 900]);
            },
            Some("sides\t2"),
            None,
        ),
        (
            "a forward arrow with more bends than its least",
            |v, _| {
                v["arrows"][2]["least"] = json!(1);
                v["arrows"][2]["changes"] = json!(1);
            },
            Some("bends\t2\t0\t1\t0"),
            None,
        ),
        (
            "kinds shorter than the nodes",
            |v, _| {
                v["kinds"].as_array_mut().unwrap().pop();
            },
            None,
            Some("refused\troutes"),
        ),
        (
            "an arrow that ends in a start dot",
            |v, _| v["kinds"][1] = json!("dot"),
            None,
            Some("refused\troutes"),
        ),
        (
            "an arrow whose end is at another state",
            |v, _| v["arrows"][2]["in"]["state"] = json!(0),
            None,
            Some("refused\troutes"),
        ),
    ];
    let mut failures = Vec::new();
    let mut run = |what: &str, v: &Value, want: Option<&str>, refused: Option<&str>, k: usize| {
        let path = folder.join(format!("{k}.json"));
        std::fs::write(&path, v.to_string()).unwrap();
        let ran = layout_check(&bin, &path);
        let ok = match (want, refused) {
            (Some(line), absent) => {
                ran.code == Some(0)
                    && ran
                        .stdout
                        .lines()
                        .any(|l| l == line || l.starts_with(&format!("{line}\t")))
                    && absent.is_none_or(|a| !ran.stdout.lines().any(|l| l.starts_with(a)))
            }
            (None, Some(line)) => {
                ran.code == Some(1)
                    && ran.stdout.contains(line)
                    && !ran.stdout.contains("routed\tyes")
            }
            (None, None) => false,
        };
        if !ok {
            failures.push(format!(
                "{name}, {what}: exit {:?}: {}{}",
                ran.code, ran.stdout, ran.stderr
            ));
        }
    };
    let n = cases.len();
    for (k, (what, change, want, refused)) in cases.into_iter().enumerate() {
        let mut v = base.clone();
        change(&mut v, &near);
        run(what, &v, want, refused, k);
    }
    let mut v = base.clone();
    v.as_object_mut().unwrap().remove("down");
    run(
        "a record without the direction of drawing",
        &v,
        None,
        Some("refused\troute facts"),
        n,
    );
    talia::test_tools::ran_child("talia-ref", &bin);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

const RETURN: &str = r#"[{"from":0,"to":1,"reversed":false,"return":false,"lane":0,"items":[0,1]},{"from":1,"to":0,"reversed":true,"return":true,"lane":1,"items":[]}]"#;

fn record(states: usize, arrows: &str, items: &str, slots: &str) -> String {
    let mut arrows: Value = serde_json::from_str(arrows).unwrap();
    let mut lanes = 0;
    for a in arrows.as_array_mut().unwrap() {
        let (from, to) = (a["from"].clone(), a["to"].clone());
        let (f, t) = (from.as_i64().unwrap(), to.as_i64().unwrap());
        lanes = lanes.max(a["lane"].as_i64().unwrap());
        let fields = [
            ("points", json!([[1000 * f + 100, 50], [1000 * t, 50]])),
            ("out", json!({"side": "r", "state": from, "slot": 0})),
            ("in", json!({"side": "l", "state": to, "slot": 0})),
            ("tracks", json!([])),
            ("label", Value::Null),
            ("loop", json!(from == to)),
            ("least", json!(0)),
            ("changes", json!(0)),
        ];
        for (key, value) in fields {
            a[key] = value;
        }
    }
    let knobs = json!({"rows": 460, "port": 160, "label": 140, "state": 170, "wrap": 120, "lane": 90, "track": 140,
        "corner": 70, "weight": 15});
    json!({
        "format": "talia-layout-record", "version": 2, "states": states, "initial": [0], "arrows": arrows,
        "dropped": 0, "items": serde_json::from_str::<Value>(items).unwrap(),
        "slots": serde_json::from_str::<Value>(slots).unwrap(), "crossings": 0, "exact": true,
        "nodes": (0..states).map(|i| json!([1000 * i, 0, 1000 * i + 100, 100])).collect::<Vec<_>>(),
        "start": null, "unrepaired": 0, "size": [1000 * states + 100, 100], "dot": null, "knobs": knobs,
        "lanes": lanes, "down": false, "kinds": vec!["state"; states],
    })
    .to_string()
}

#[test]
fn the_lean_checker_refuses_a_record_that_is_not_well_formed() {
    let test = "the_lean_checker_refuses_a_record_that_is_not_well_formed";
    let Some(bin) = reference_for(test) else {
        return;
    };
    let folder = out_folder("layout-refused");
    let one = r#"[{"from":0,"to":1,"reversed":false,"return":false,"lane":0,"items":[0,1,2]}]"#;
    let cases = [
        (
            "well formed",
            record(
                2,
                one,
                r#"[{"kind":"state","state":0},{"kind":"label","arrow":0},{"kind":"state","state":1}]"#,
                "[[0],[1],[2]]",
            ),
            None,
        ),
        (
            "a number in a chain that is not an item",
            record(
                2,
                r#"[{"from":0,"to":1,"reversed":false,"return":false,"lane":0,"items":[0,99,1]}]"#,
                r#"[{"kind":"state","state":0},{"kind":"state","state":1}]"#,
                "[[0],[99],[1]]",
            ),
            Some("refused\twell-layered"),
        ),
        (
            "a chain through the item of another state",
            record(
                3,
                r#"[{"from":0,"to":2,"reversed":false,"return":false,"lane":0,"items":[0,1,2]}]"#,
                r#"[{"kind":"state","state":0},{"kind":"state","state":1},{"kind":"state","state":2}]"#,
                "[[0],[1],[2]]",
            ),
            Some("refused\trepresents"),
        ),
        (
            "an item of a state that the diagram does not have",
            record(
                2,
                one,
                r#"[{"kind":"state","state":0},{"kind":"pass"},{"kind":"state","state":1},{"kind":"state","state":7}]"#,
                "[[0,3],[1],[2]]",
            ),
            Some("refused\trepresents"),
        ),
        (
            "a label of an arrow that does not exist",
            record(
                2,
                one,
                r#"[{"kind":"state","state":0},{"kind":"label","arrow":42},{"kind":"state","state":1}]"#,
                "[[0],[1],[2]]",
            ),
            Some("refused\trepresents"),
        ),
        (
            "an empty layout of a diagram with states",
            record(
                2,
                r#"[{"from":0,"to":1,"reversed":false,"return":false,"lane":0,"items":[]}]"#,
                "[]",
                "[]",
            ),
            Some("refused\trepresents"),
        ),
        (
            "a well formed return",
            record(
                2,
                RETURN,
                r#"[{"kind":"state","state":0},{"kind":"state","state":1}]"#,
                "[[0],[1]]",
            ),
            None,
        ),
        (
            "a return to a state that the diagram does not have",
            record(
                2,
                &RETURN.replace(r#""from":1,"to":0"#, r#""from":1,"to":7"#),
                r#"[{"kind":"state","state":0},{"kind":"state","state":1}]"#,
                "[[0],[1]]",
            ),
            Some("refused\tclosed"),
        ),
        (
            "a forward arrow marked as a return to escape the check of its chain",
            record(
                2,
                r#"[{"from":0,"to":1,"reversed":true,"return":true,"lane":1,"items":[]}]"#,
                r#"[{"kind":"state","state":0},{"kind":"state","state":1}]"#,
                "[[0],[1]]",
            ),
            Some("refused\trepresents"),
        ),
        (
            "a record of version 1",
            record(
                2,
                one,
                r#"[{"kind":"state","state":0},{"kind":"label","arrow":0},{"kind":"state","state":1}]"#,
                "[[0],[1],[2]]",
            )
            .replace(r#""version":2"#, r#""version":1"#),
            Some("record\trejected\ta record of version 1"),
        ),
    ];
    let mut failures = Vec::new();
    for (k, (name, text, refused)) in cases.into_iter().enumerate() {
        let path = folder.join(format!("{k}.json"));
        std::fs::write(&path, &text).unwrap();
        let ran = layout_check(&bin, &path);
        let answered = ran.stdout.lines().any(|line| {
            line.starts_with("swap\t")
                || line.starts_with("minimum\t")
                || line.starts_with("count\t")
        });
        let ok = match refused {
            None => ran.code == Some(0) && ran.stdout.contains("represents\tyes"),
            Some(line) => ran.code == Some(1) && ran.stdout.contains(line) && !answered,
        };
        if !ok {
            failures.push(format!(
                "{name}: exit {:?}: {}{}",
                ran.code, ran.stdout, ran.stderr
            ));
        }
    }
    talia::test_tools::ran_child("talia-ref", &bin);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn the_lean_checker_reads_the_records_of_50_random_inputs_and_finds_what_the_rust_tests_find() {
    let test =
        "the_lean_checker_reads_the_records_of_50_random_inputs_and_finds_what_the_rust_tests_find";
    let Some(bin) = reference_for(test) else {
        return;
    };
    let folder = out_folder("layout-random");
    let mut failures = Vec::new();
    for seed in 1..=50 {
        let input = crate::view::layout_random::graph(seed);
        let record = talia::view::diagram_layout::record(&input);
        let path = folder.join(format!("{seed}.json"));
        std::fs::write(&path, &record).unwrap();
        let ran = layout_check(&bin, &path);
        if !ran.success {
            failures.push(format!(
                "seed {seed}: talia-ref --layout: {}{}",
                ran.stdout, ran.stderr
            ));
            continue;
        }
        let mut lean = BTreeSet::new();
        let mut route = BTreeSet::new();
        for line in ran.stdout.lines().skip(1) {
            let kind = line.split('\t').next().unwrap_or("");
            match kind {
                _ if line.ends_with("\tyes") => {}
                "dropped" | "count" | "swap" | "minimum" => {
                    lean.insert(line.replace('\t', " "));
                }
                _ => {
                    route.insert(format!("seed {seed}\t{}", line.replace('\t', " ")));
                }
            }
        }
        let rust: BTreeSet<String> = layout_order::findings(&layout_order::order_of(&record))
            .into_iter()
            .chain(layout_order::dropped(&record))
            .collect();
        if lean != rust {
            failures.push(format!(
                "seed {seed}: Lean {lean:?}, the Rust order test {rust:?}"
            ));
        }
        let known = known_for(&format!("seed {seed}"));
        if route != known {
            failures.push(format!(
                "seed {seed}: the Lean route checks {route:?}, the known list {known:?}"
            ));
        }
    }
    talia::test_tools::ran_child("talia-ref", &bin);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn the_lean_checker_passes_the_repaired_return_beside_a_label_and_finds_one_moved_onto_it() {
    let test =
        "the_lean_checker_passes_the_repaired_return_beside_a_label_and_finds_one_moved_onto_it";
    let Some(bin) = reference_for(test) else {
        return;
    };
    let folder = out_folder("layout-label");
    let input = include_str!("../../../../fixtures/layout/label-through-return.txt");
    let record = talia::view::diagram_layout::record(input);
    let path = folder.join("repaired.json");
    std::fs::write(&path, &record).unwrap();
    let ran = layout_check(&bin, &path);
    let faults: Vec<&str> = ran
        .stdout
        .lines()
        .skip(1)
        .filter(|l| {
            !l.ends_with("\tyes") && !l.starts_with("swap\t") && !l.starts_with("minimum\t")
        })
        .collect();
    assert!(
        ran.code == Some(0) && faults.is_empty(),
        "the repaired layout: exit {:?}: {faults:?}",
        ran.code
    );
    let mut v: Value = serde_json::from_str(&record).unwrap();
    let arrows = v["arrows"].as_array().unwrap();
    let back: Vec<usize> = (0..arrows.len())
        .filter(|&k| arrows[k]["return"] == true)
        .collect();
    assert!(back.len() >= 2, "two returns");
    let (j, k) = (back[0], back[1]);
    let p = &arrows[k]["points"];
    let (x0, y0, x1, y1) = (
        p[0][0].as_i64().unwrap(),
        p[0][1].as_i64().unwrap(),
        p[1][0].as_i64().unwrap(),
        p[1][1].as_i64().unwrap(),
    );
    let (mx, my) = ((x0 + x1) / 2, (y0 + y1) / 2);
    v["arrows"][j]["label"] = json!([mx - 50, my - 50, mx + 50, my + 50]);
    let path = folder.join("moved.json");
    std::fs::write(&path, v.to_string()).unwrap();
    let ran = layout_check(&bin, &path);
    let want = format!("through-label\t{k}\t{j}");
    assert!(
        ran.code == Some(0) && ran.stdout.lines().any(|l| l == want),
        "a label moved onto a return: exit {:?}: {}",
        ran.code,
        ran.stdout
    );
    talia::test_tools::ran_child("talia-ref", &bin);
}

#[test]
fn the_lean_checker_reports_each_known_wrong_drawing_of_the_engine() {
    let test = "the_lean_checker_reports_each_known_wrong_drawing_of_the_engine";
    let Some(bin) = reference_for(test) else {
        return;
    };
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/layout/wrong");
    let expected = std::fs::read_to_string(dir.join("expected.tsv")).unwrap();
    let mut failures = Vec::new();
    let mut n = 0;
    for row in expected.lines().filter(|l| !l.trim().is_empty()) {
        let (file, line) = row.split_once('\t').unwrap();
        let ran = layout_check(&bin, &dir.join(file));
        if ran.code != Some(0) || !ran.stdout.lines().any(|l| l == line) {
            failures.push(format!(
                "{file}: wanted {line:?}, exit {:?}: {}",
                ran.code, ran.stdout
            ));
        }
        n += 1;
    }
    talia::test_tools::ran_child("talia-ref", &bin);
    let files = std::fs::read_dir(&dir)
        .unwrap()
        .filter(|e| {
            e.as_ref()
                .unwrap()
                .path()
                .extension()
                .is_some_and(|x| x == "json")
        })
        .count();
    assert!(
        n == files && n >= 6,
        "{n} rows in expected.tsv for {files} known wrong drawings"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn the_lean_checker_refuses_or_reports_each_hostile_record() {
    let test = "the_lean_checker_refuses_or_reports_each_hostile_record";
    let Some(bin) = reference_for(test) else {
        return;
    };
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/layout/hostile");
    let expected = std::fs::read_to_string(dir.join("expected.tsv")).unwrap();
    let mut failures = Vec::new();
    let mut n = 0;
    for row in expected.lines().filter(|l| !l.trim().is_empty()) {
        let mut parts = row.splitn(3, '\t');
        let (file, code, line) = (
            parts.next().unwrap(),
            parts.next().unwrap().parse::<i32>().unwrap(),
            parts.next().unwrap(),
        );
        let ran = layout_check(&bin, &dir.join(file));
        let printed = ran
            .stdout
            .lines()
            .any(|l| l == line || l.starts_with(&format!("{line}\t")));
        let answered_on_a_refused_record = code == 1 && ran.stdout.contains("routed\tyes");
        if ran.code != Some(code) || !printed || answered_on_a_refused_record {
            failures.push(format!(
                "{file}: wanted exit {code} and {line:?}, got exit {:?}: {}",
                ran.code, ran.stdout
            ));
        }
        n += 1;
    }
    let files = std::fs::read_dir(&dir)
        .unwrap()
        .filter(|e| {
            e.as_ref()
                .unwrap()
                .path()
                .extension()
                .is_some_and(|x| x == "json")
        })
        .count();
    talia::test_tools::ran_child("talia-ref", &bin);
    assert!(
        n == files && n >= 30,
        "{n} rows in expected.tsv for {files} hostile records"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
