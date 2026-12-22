use super::*;

const REPORT: &str = r#"{"format":"talia-check-v1","jobs":[
{"property":"small","spec":"main","scenario":"one","actual":"Counterexample","engine":"native","trace":{"steps":[]}},
{"property":"small","spec":"main","scenario":"two","actual":"Counterexample","engine":"native","trace":{"steps":[]}},
{"property":"bad","spec":"main","scenario":"","actual":"ToolError","engine":"native","trace":{"steps":[]}},
{"property":"small","spec":"main","scenario":"one","actual":"Counterexample","engine":"tlc","trace":{"steps":[]}},
{"property":"cs.done","spec":"main","scenario":"","actual":"Witness","engine":"native","trace":null,
 "index_results":[{"property":"cs[0].done","spec":"main","scenario":"","actual":"Witness","engine":"native","trace":{"steps":[]}}]},
{"property":"live","spec":"main","scenario":"","actual":"Holds","engine":"native","trace":null}]}"#;

fn ran(stdout: &str, code: i32) -> results::Ran {
    results::Ran {
        code: Some(code),
        signal: None,
        stdout: stdout.as_bytes().to_vec(),
        stderr: String::new(),
        timed_out: false,
        interrupted: false,
    }
}

fn lines(body: &[&str]) -> String {
    let mut out = String::from("format\ttalia-ref-trace\t2\n");
    for line in body {
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn result(answer: &Answer) -> String {
    match answer {
        Answer::Accepted => "accepted".into(),
        Answer::Rejected(why) => format!("rejected({why})"),
        Answer::NotChecked(class, why) => format!("out({}: {why})", class.as_deref().unwrap_or("")),
        Answer::Error(why) => format!("error({why})"),
    }
}

#[test]
fn certificate_claims_keep_their_ordinals() {
    let claims = claims_of(REPORT).unwrap();
    let got: Vec<(usize, Vec<usize>, &str, &str)> = claims
        .iter()
        .map(|c| {
            (
                c.ordinal,
                c.path.clone(),
                c.scenario.as_str(),
                c.engine.as_str(),
            )
        })
        .collect();
    assert_eq!(
        got,
        vec![
            (0, vec![0], "one", "native"),
            (1, vec![1], "two", "native"),
            (3, vec![3], "one", "tlc"),
            (5, vec![4, 0], "", "native"),
        ]
    );
}

#[test]
fn certificate_lines_pair_with_claims_by_ordinal() {
    let claims = claims_of(REPORT).unwrap();
    let out = lines(&[
        "trace\t1\tsmall\tCounterexample\tnative\trejected\tstep 1 is no step",
        "trace\t0\tsmall\tCounterexample\tnative\taccepted",
        "trace\t5\tcs[0].done\tWitness\tnative\tout\tmodel\ta scenario",
        "trace\t3\tsmall\tCounterexample\ttlc\terror\ta name",
    ]);
    let got: Vec<String> = answers(&ran(&out, 0), &claims, 60)
        .unwrap()
        .iter()
        .map(result)
        .collect();
    assert_eq!(
        got,
        [
            "accepted",
            "rejected(step 1 is no step)",
            "error(a name)",
            "out(model: a scenario)"
        ]
    );
}

#[test]
fn certificate_a_claim_with_no_line_is_an_error() {
    let claims = claims_of(REPORT).unwrap();
    let out = lines(&["trace\t0\tsmall\tCounterexample\tnative\taccepted"]);
    let got: Vec<String> = answers(&ran(&out, 0), &claims, 60)
        .unwrap()
        .iter()
        .map(result)
        .collect();
    assert_eq!(got[0], "accepted");
    for other in &got[1..] {
        assert_eq!(other, "error(the checker gave no answer for this trace)");
    }
}

#[test]
fn certificate_a_duplicate_foreign_or_unknown_line_fails_every_claim() {
    let claims = claims_of(REPORT).unwrap();
    let ok = "trace\t0\tsmall\tCounterexample\tnative\taccepted";
    for (case, body, wanted) in [
        ("duplicate", vec![ok, ok], "answered twice"),
        (
            "tool-error",
            vec!["trace\t2\tbad\tToolError\tnative\taccepted"],
            "did not make",
        ),
        (
            "other-engine",
            vec!["trace\t0\tsmall\tCounterexample\ttlc\taccepted"],
            "did not make",
        ),
        (
            "no-ordinal",
            vec!["trace\tsmall\tCounterexample\tnative\taccepted"],
            "did not make",
        ),
        (
            "unknown-answer",
            vec!["trace\t0\tsmall\tCounterexample\tnative\tfine"],
            "not of the format",
        ),
        ("unknown-line", vec!["note\thello"], "not of the format"),
    ] {
        let error = answers(&ran(&lines(&body), 0), &claims, 60)
            .err()
            .unwrap_or_else(|| panic!("{case}: no error"));
        assert!(error.contains(wanted), "{case}: {error}");
    }
}

#[test]
fn certificate_a_binding_failure_is_no_fault_of_talia() {
    let claims = claims_of(REPORT).unwrap();
    let unbound = answers(
        &ran(&lines(&["report\tunbound\tthe entry differs"]), 1),
        &claims,
        60,
    )
    .unwrap_err();
    assert!(unbound.starts_with(UNBOUND), "{unbound}");
    assert!(!unbound.contains("fault"), "{unbound}");
    let unread = answers(
        &ran(&lines(&["report\trejected\tthe text ends"]), 1),
        &claims,
        60,
    )
    .unwrap_err();
    assert!(
        unread.starts_with("Talia fault: the checker cannot read"),
        "{unread}"
    );
}

#[test]
fn certificate_a_failed_checker_gives_no_answer() {
    let claims = claims_of(REPORT).unwrap();
    let mut late = ran("", 0);
    late.timed_out = true;
    assert!(
        answers(&late, &claims, 7)
            .unwrap_err()
            .contains("--timeout 7 s")
    );
    let crash = ran(
        &lines(&["trace\t0\tsmall\tCounterexample\tnative\taccepted"]),
        3,
    );
    assert!(
        answers(&crash, &claims, 60)
            .unwrap_err()
            .contains("exit code 3")
    );
    let mut binary = ran("", 0);
    binary.stdout = vec![0xff, 0xfe];
    assert!(
        answers(&binary, &claims, 60)
            .unwrap_err()
            .contains("not text")
    );
    assert!(
        answers(&ran("format\ttalia-ref-trace\t1\n", 0), &claims, 60)
            .unwrap_err()
            .contains("has no line")
    );
}
