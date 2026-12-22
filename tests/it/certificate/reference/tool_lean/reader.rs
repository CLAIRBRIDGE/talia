use super::*;

#[test]
fn the_classes_are_the_closed_list() {
    let Some(bin) = reference_for("the_classes_are_the_closed_list") else {
        return;
    };
    let ran = run(Command::new(&bin).arg("--version"), Duration::from_secs(30));
    assert_eq!(ran.code, Some(0), "{}{}", ran.stdout, ran.stderr);
    let model = run_reference(&bin, Path::new("tests/fixtures/always-stop/late.tal"));
    assert!(
        model.failed.is_none() && model.states.is_some(),
        "the reference gives no result for the model: {:?} {:?}",
        model.failed,
        model.states
    );
    let lines: Vec<&str> = ran.stdout.lines().collect();
    assert_eq!(lines.first(), Some(&"talia-ref\ttalia-ref-trace\t2"));
    let toolchain = std::fs::read_to_string("proofs/lean-toolchain").unwrap();
    let version = toolchain.trim().rsplit(":v").next().unwrap();
    assert_eq!(
        lines.get(1).copied(),
        Some(format!("lean\t{version}").as_str())
    );
    let classes: Vec<&str> = lines
        .iter()
        .filter_map(|line| line.strip_prefix("out\t"))
        .map(|rest| rest.split('\t').next().unwrap())
        .collect();
    assert_eq!(classes, CLASSES, "{}", ran.stdout);
}

#[test]
fn a_file_that_cannot_be_read_exits_2() {
    let Some(bin) = reference_for("a_file_that_cannot_be_read_exits_2") else {
        return;
    };
    let entry = Path::new("tests/fixtures/certificate/counter.tal");
    let folder = out_folder("unread");
    let runs = [
        run_trace_check(&bin, entry, &folder.join("no-such-report.json")),
        run_trace_check(&bin, &folder.join("no-such-entry.tal"), entry),
        run(
            Command::new(&bin).args(["--trace", "only-one-file"]),
            Duration::from_secs(30),
        ),
        run(
            Command::new(&bin).args(["--version", "extra"]),
            Duration::from_secs(30),
        ),
    ];
    for ran in runs {
        assert_eq!(ran.code, Some(2), "{}{}", ran.stdout, ran.stderr);
        assert!(ran.stdout.is_empty(), "{}", ran.stdout);
    }
}

enum Wanted {
    Report(&'static str),
    Small(&'static str),
}

fn edited(report: &Value, edit: impl Fn(&mut Value)) -> Vec<u8> {
    let mut report = report.clone();
    edit(&mut report);
    report.to_string().into_bytes()
}

fn small(report: &mut Value) -> &mut Value {
    report["jobs"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|job| job["property"] == "small")
        .unwrap()
}

fn replaced(text: &str, from: &str, to: &str) -> Vec<u8> {
    assert!(text.contains(from), "no {from} in the report");
    text.replacen(from, to, 1).into_bytes()
}

#[test]
fn the_reader_rejects_what_it_does_not_understand() {
    let Some(bin) = reference_for("the_reader_rejects_what_it_does_not_understand") else {
        return;
    };
    let folder = out_folder("reader");
    let entry = "tests/fixtures/certificate/counter.tal";
    let report = talia_report(Path::new(entry)).unwrap();
    let text = report.to_string();
    assert!(
        text.contains("\"property\":\"small\"") && text.contains("\"diagnosis\":null"),
        "the report of counter.tal: {text}"
    );
    let mut half = text.len() / 2;
    while !text.is_char_boundary(half) {
        half -= 1;
    }
    let deep = format!(
        "\"diagnosis\":{}{}",
        "[".repeat(1_000_000),
        "]".repeat(1_000_000)
    );
    let mut not_utf8 = replaced(&text, "\"property\":\"small\"", "\"property\":\"sm#ll\"");
    let at = not_utf8.iter().position(|byte| *byte == b'#').unwrap();
    not_utf8[at] = 0xff;
    let cases: Vec<(&str, Vec<u8>, Wanted)> = vec![
        (
            "control",
            text.clone().into_bytes(),
            Wanted::Small("accepted"),
        ),
        (
            "truncated",
            text.as_bytes()[..half].to_vec(),
            Wanted::Report("the text ends"),
        ),
        (
            "empty",
            Vec::new(),
            Wanted::Report("the text ends where a value is wanted"),
        ),
        (
            "text-after",
            format!("{text} {text}").into_bytes(),
            Wanted::Report("text after the value"),
        ),
        (
            "duplicate-property",
            replaced(
                &text,
                "\"property\":\"small\"",
                "\"property\":\"small\",\"property\":\"two\"",
            ),
            Wanted::Report("the key \"property\" twice in one object"),
        ),
        (
            "duplicate-actual",
            replaced(
                &text,
                "\"actual\":\"Counterexample\"",
                "\"actual\":\"Counterexample\",\"actual\":\"Witness\"",
            ),
            Wanted::Report("the key \"actual\" twice in one object"),
        ),
        (
            "number-as-string",
            edited(&report, |report| {
                small(report)["trace"]["steps"][1]["changes"][0]["after"] = "1".into();
            }),
            Wanted::Small("rejected(the value \"1\" of x is no integer)"),
        ),
        (
            "fraction",
            edited(&report, |report| {
                small(report)["trace"]["steps"][1]["changes"][0]["after"] = 1.5.into();
            }),
            Wanted::Small(
                "rejected(a value of x is a number with a fraction or an exponent, not an integer, \
                 a Boolean, a case name or a map with integer keys)",
            ),
        ),
        (
            "index-as-string",
            edited(&report, |report| {
                small(report)["trace"]["steps"][1]["index"] = "1".into();
            }),
            Wanted::Report("the index of step 1 of the trace of job"),
        ),
        (
            "initial-as-string",
            edited(&report, |report| {
                small(report)["trace"]["steps"][0]["initial"] = "true".into();
            }),
            Wanted::Report("the field initial of step 0 of the trace of job"),
        ),
        (
            "unknown-field-of-a-change",
            edited(&report, |report| {
                small(report)["trace"]["steps"][1]["changes"][0]["note"] = 1.into();
            }),
            Wanted::Report("has a field that the reader does not know: note"),
        ),
        (
            "unknown-field-of-a-step",
            edited(&report, |report| {
                small(report)["trace"]["steps"][1]["skip"] = true.into();
            }),
            Wanted::Report("has a field that the reader does not know: skip"),
        ),
        (
            "unknown-field-of-a-trace",
            edited(&report, |report| {
                small(report)["trace"]["from"] = 1.into();
            }),
            Wanted::Report("has a field that the reader does not know: from"),
        ),
        (
            "unknown-field-of-a-job",
            edited(&report, |report| {
                small(report)["certified"] = true.into();
            }),
            Wanted::Report("has a field that the reader does not know: certified"),
        ),
        (
            "unknown-field-of-the-report",
            edited(&report, |report| report["claims"] = Value::Array(vec![])),
            Wanted::Report("the report has a field that the reader does not know: claims"),
        ),
        (
            "missing-before",
            edited(&report, |report| {
                let change = &mut small(report)["trace"]["steps"][1]["changes"][0];
                change.as_object_mut().unwrap().remove("before");
            }),
            Wanted::Report("has no field before"),
        ),
        (
            "missing-initial",
            edited(&report, |report| {
                let step = &mut small(report)["trace"]["steps"][0];
                step.as_object_mut().unwrap().remove("initial");
            }),
            Wanted::Report("has no field initial"),
        ),
        (
            "missing-end",
            edited(&report, |report| {
                let trace = &mut small(report)["trace"];
                trace.as_object_mut().unwrap().remove("end");
            }),
            Wanted::Report("has no field end"),
        ),
        (
            "missing-actual",
            edited(&report, |report| {
                small(report).as_object_mut().unwrap().remove("actual");
            }),
            Wanted::Report("has no field actual"),
        ),
        (
            "wrong-format",
            edited(&report, |report| report["format"] = "talia-check-v2".into()),
            Wanted::Report("the format talia-check-v2 is not talia-check-v1"),
        ),
        (
            "deep-nesting",
            replaced(&text, "\"diagnosis\":null", &deep),
            Wanted::Report("the text nests deeper than 256 levels"),
        ),
        (
            "control-character",
            replaced(
                &text,
                "\"property\":\"small\"",
                "\"property\":\"sm\u{1}all\"",
            ),
            Wanted::Report("a control character in a string"),
        ),
        (
            "lone-surrogate",
            replaced(&text, "\"property\":\"small\"", "\"property\":\"\\udc00\""),
            Wanted::Report("a lone low surrogate escape"),
        ),
        (
            "not-utf8",
            not_utf8,
            Wanted::Report("a string that is not UTF-8"),
        ),
        (
            "duplicate-key-in-a-change",
            replaced(&text, "\"before\":0,", "\"before\":0,\"before\":1,"),
            Wanted::Report("the key \"before\" twice in one object"),
        ),
        (
            "path-with-text-after-the-key",
            edited(&report, |report| {
                small(report)["trace"]["steps"][1]["changes"][0]["path"] = "x[1]y".into();
            }),
            Wanted::Small("rejected(the change path x[1]y is no name with keys in brackets)"),
        ),
    ];
    let mut failures = Vec::new();
    for (case, bytes, wanted) in cases {
        let path = folder.join(format!("{case}.json"));
        std::fs::write(&path, &bytes).unwrap();
        let ran = run_trace_check(&bin, Path::new(entry), &path);
        let got = match &wanted {
            Wanted::Report(reason) => {
                let line = ran
                    .stdout
                    .lines()
                    .find(|line| line.starts_with("report\trejected\t"));
                let ok = ran.code == Some(1)
                    && !ran.stdout.contains("\taccepted")
                    && line.is_some_and(|line| line.contains(reason));
                (!ok).then(|| {
                    format!(
                        "wanted exit 1 and a rejection with {reason:?}; got exit {:?}: {}{}",
                        ran.code,
                        ran.stdout.trim(),
                        ran.stderr.trim()
                    )
                })
            }
            Wanted::Small(answer) => match trace_lines(&ran) {
                Ok(lines) => {
                    let got = lines
                        .iter()
                        .find(|line| line.job == "small")
                        .map_or("no line for small", |line| line.answer.as_str());
                    (got != *answer).then(|| format!("wanted {answer}, got {got}"))
                }
                Err(why) => Some(why),
            },
        };
        eprintln!("{case}: {}", got.as_deref().unwrap_or("as wanted"));
        if let Some(why) = got {
            failures.push(format!(
                "{case}: {}",
                why.chars().take(400).collect::<String>()
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn two_changes_of_one_path_in_one_step_reject() {
    let Some(bin) = reference_for("two_changes_of_one_path_in_one_step_reject") else {
        return;
    };
    let folder = out_folder("overlap");
    let counter = "tests/fixtures/certificate/counter.tal";
    let indexed = "tests/fixtures/certificate/indexed/main.tal";
    let counter_report = talia_report(Path::new(counter)).unwrap();
    let indexed_report = talia_report(Path::new(indexed)).unwrap();
    let with_changes = |report: &Value, job: &str, step: usize, changes: Value| {
        let mut report = report.clone();
        let one = report["jobs"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|one| one["property"] == job)
            .unwrap();
        one["trace"]["steps"][step]["changes"] = changes;
        report
    };
    let cell = indexed_report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|one| one["property"] == "cs[1].small")
        .unwrap()["trace"]["steps"]
        .clone();
    let whole = cell[0]["changes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|change| change["path"] == "cs.n")
        .unwrap()["after"]
        .clone();
    assert_eq!(cell[1]["changes"][0]["path"], "cs.n[1]", "{cell}");
    let mut map_overlap =
        vec![serde_json::json!({ "path": "cs.n", "before": whole, "after": whole })];
    map_overlap.extend(cell[1]["changes"].as_array().unwrap().iter().cloned());
    let cases = [
        (
            "same-path-twice",
            counter,
            "small",
            with_changes(
                &counter_report,
                "small",
                1,
                serde_json::json!([
                    { "path": "x", "before": 0, "after": 1 },
                    { "path": "x", "before": 1, "after": 2 },
                ]),
            ),
            "rejected(step 1 changes x twice, or a path that overlaps another change of the step)",
        ),
        (
            "overlapping-paths",
            counter,
            "small",
            with_changes(
                &counter_report,
                "small",
                1,
                serde_json::json!([
                    { "path": "x", "before": 0, "after": 1 },
                    { "path": "x[1]", "before": 0, "after": 1 },
                ]),
            ),
            "rejected(step 1 changes x[1] twice, or a path that overlaps another change of the step)",
        ),
        (
            "control-indexed",
            indexed,
            "cs[1].small",
            indexed_report.clone(),
            "accepted",
        ),
        (
            "overlapping-map-paths",
            indexed,
            "cs[1].small",
            with_changes(&indexed_report, "cs[1].small", 1, Value::Array(map_overlap)),
            "rejected(step 1 changes cs.n[1] twice, or a path that overlaps another change of the \
             step)",
        ),
    ];
    let mut failures = Vec::new();
    for (case, entry, job, report, wanted) in cases {
        let path = folder.join(format!("{case}.json"));
        std::fs::write(&path, report.to_string()).unwrap();
        let got = match check_traces(&bin, Path::new(entry), &path) {
            Ok(lines) => lines
                .iter()
                .find(|line| line.job == job)
                .map_or(format!("no line for {job}"), |line| line.answer.clone()),
            Err(why) => why,
        };
        eprintln!("{case}: {got}");
        if got != wanted {
            failures.push(format!("{case}: wanted {wanted}, got {got}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn a_report_is_bound_to_the_files_that_the_check_reads() {
    let Some(bin) = reference_for("a_report_is_bound_to_the_files_that_the_check_reads") else {
        return;
    };
    let folder = out_folder("binding");
    let counter = "tests/fixtures/certificate/counter.tal";
    let other = "tests/fixtures/certificate/counter_other.tal";
    let indexed = "tests/fixtures/certificate/indexed/main.tal";
    let report = talia_report(Path::new(counter)).unwrap();
    let hashed = talia_report_with(
        Path::new(counter),
        &["--engine", "native", "--workers", "1", "--no-source-text"],
    )
    .unwrap();
    assert!(hashed["sources"][0]["sha256"].is_string(), "{hashed}");
    let indexed_report = talia_report(Path::new(indexed)).unwrap();
    let alone = folder.join("alone");
    let swapped = folder.join("swapped");
    for dir in [&alone, &swapped] {
        std::fs::create_dir(dir).unwrap();
        std::fs::copy(indexed, dir.join("main.tal")).unwrap();
    }
    let cell = std::fs::read_to_string("tests/fixtures/certificate/indexed/cell.tal").unwrap();
    std::fs::write(swapped.join("cell.tal"), format!("{cell}# another text\n")).unwrap();
    let alone_entry = alone.join("main.tal");
    let swapped_entry = swapped.join("main.tal");
    let cases: Vec<(&str, &Path, Vec<u8>, Option<&str>)> = vec![
        (
            "control",
            Path::new(counter),
            report.to_string().into_bytes(),
            None,
        ),
        (
            "control-indexed",
            Path::new(indexed),
            indexed_report.to_string().into_bytes(),
            None,
        ),
        (
            "another-model",
            Path::new(other),
            report.to_string().into_bytes(),
            Some("is not the text of a file that the check reads"),
        ),
        (
            "hash-only",
            Path::new(counter),
            hashed.to_string().into_bytes(),
            Some("holds only the hash of"),
        ),
        (
            "no-sources",
            Path::new(counter),
            edited(&report, |report| {
                report.as_object_mut().unwrap().remove("sources");
            }),
            Some("the report has no field sources"),
        ),
        (
            "one-more-source",
            Path::new(counter),
            edited(&report, |report| {
                report["sources"]
                    .as_array_mut()
                    .unwrap()
                    .push(serde_json::json!({ "file": "extra.tal", "text": "state y: Int\n" }));
            }),
            Some("the text of extra.tal in the report is not the text of a file"),
        ),
        (
            "use-not-in-the-folder",
            &alone_entry,
            indexed_report.to_string().into_bytes(),
            Some("the model uses cell, and the folder of the entry has no file cell.tal"),
        ),
        (
            "use-of-another-text",
            &swapped_entry,
            indexed_report.to_string().into_bytes(),
            Some("is not the text of a file that the check reads"),
        ),
    ];
    let mut failures = Vec::new();
    for (case, entry, bytes, wanted) in cases {
        let path = folder.join(format!("{case}.json"));
        std::fs::write(&path, &bytes).unwrap();
        let ran = run_trace_check(&bin, entry, &path);
        let got = match wanted {
            Some(reason) => {
                let line = ran
                    .stdout
                    .lines()
                    .find(|line| line.starts_with("report\tunbound\t"));
                let ok = ran.code == Some(1)
                    && !ran.stdout.contains("\taccepted")
                    && line.is_some_and(|line| line.contains(reason));
                (!ok).then(|| format!("wanted exit 1 and unbound with {reason:?}"))
            }
            None => match trace_lines(&ran) {
                Ok(lines) => {
                    let value: Value = serde_json::from_slice(&bytes).unwrap();
                    let claims = crate::certificate::certify::claims(&value);
                    let pairs: Vec<(usize, String)> = lines
                        .iter()
                        .map(|l| (l.ordinal, l.answer.clone()))
                        .collect();
                    let wanted: Vec<(usize, String)> = claims
                        .iter()
                        .map(|c| (c.0, "accepted".to_string()))
                        .collect();
                    (pairs != wanted).then(|| format!("lines {pairs:?}, wanted {wanted:?}"))
                }
                Err(why) => Some(why),
            },
        };
        eprintln!("{case}: {}", got.as_deref().unwrap_or("as wanted"));
        if let Some(why) = got {
            failures.push(format!(
                "{case}: {why}; got exit {:?}: {}{}",
                ran.code,
                ran.stdout.trim(),
                ran.stderr.trim()
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
