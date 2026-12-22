use super::*;

#[test]
fn parity_symbolic_decision_table() {
    decision_table(false);
}

#[test]
#[ignore = "requires a separate Z3 5.1.0 executable in TALIA_TEST_Z3_FALLBACK"]
fn parity_symbolic_child_decision_table() {
    assert!(fallback_z3().is_some(), "set TALIA_TEST_Z3_FALLBACK");
    decision_table(true);
}

fn decision_table(child: bool) {
    if !tools_found("parity_symbolic_decision_table") {
        return;
    }
    let _guard = TOOLS.lock().unwrap_or_else(|error| error.into_inner());
    let temporary = TempDir::new("ps-table");
    let mut failures = Vec::new();
    let clean: &[(&str, &str, &str)] = &[
        ("symbolic", "main/good", BH),
        ("apalache", "main/good", BH),
        ("symbolic", "main/<structural>", BH),
        ("apalache", "main/<structural>", BH),
    ];
    let bad = |z3: &'static str,
               apalache: &'static str|
     -> [(&'static str, &'static str, &'static str); 2] {
        [
            ("symbolic", "bad/zzbad", z3),
            ("apalache", "bad/zzbad", apalache),
        ]
    };
    let expect = |exit, definite, inconclusive| Expect {
        exit,
        definite,
        inconclusive,
        actual: &[],
    };
    #[allow(clippy::type_complexity)]
    let rows: Vec<(
        &str,
        Option<&str>,
        Option<&str>,
        Stop,
        Stop,
        Vec<(&str, &str, &str)>,
        Expect,
    )> = vec![
        (
            "mm_agree",
            Some(CE),
            Some(CE),
            None,
            None,
            [
                &bad(CE, CE)[..],
                &[
                    ("symbolic", "main/zzlive", CE),
                    ("apalache", "main/zzlive", NC),
                ],
            ]
            .concat(),
            expect(0, 4, 0),
        ),
        (
            "ff_agree",
            None,
            Some(CE),
            None,
            None,
            bad(CE, CE).to_vec(),
            expect(1, 4, 0),
        ),
        (
            "mt",
            Some(CE),
            Some(CE),
            Some(("zzbad", "oom")),
            None,
            [&bad(CE, TO)[..], &[("apalache", "bad/<structural>", TO)]].concat(),
            expect(0, 2, 2),
        ),
        (
            "ft",
            None,
            Some(CE),
            Some(("zzbad", "oom")),
            None,
            bad(CE, TO).to_vec(),
            expect(1, 2, 2),
        ),
        (
            "tf",
            None,
            Some(CE),
            None,
            Some(("700001", "timeout")),
            bad(TO, CE).to_vec(),
            expect(1, 3, 1),
        ),
        (
            "tt",
            Some(CE),
            Some(CE),
            Some(("zzbad", "oom")),
            Some(("700001", "timeout")),
            bad(TO, TO).to_vec(),
            expect(0, 2, 2),
        ),
        (
            "et",
            Some(CE),
            Some(CE),
            Some(("zzbad", "oom")),
            Some(("700001", "other")),
            bad(TE, TO).to_vec(),
            expect(1, 2, 2),
        ),
        (
            "te",
            Some(CE),
            Some(CE),
            Some(("zzbad", "exit99")),
            Some(("700001", "timeout")),
            [&bad(TO, TE)[..], &[("apalache", "bad/<structural>", BH)]].concat(),
            expect(1, 3, 1),
        ),
        (
            "me",
            Some(CE),
            Some(CE),
            Some(("zzbad", "exit99")),
            None,
            bad(CE, TE).to_vec(),
            expect(1, 4, 0),
        ),
        (
            "fu",
            Some(CE),
            None,
            None,
            None,
            vec![
                ("symbolic", "main/zzlive", CE),
                ("apalache", "main/zzlive", NC),
            ],
            expect(1, 4, 0),
        ),
        (
            "eu",
            Some(CE),
            Some(CE),
            None,
            Some(("900913", "other")),
            vec![
                ("symbolic", "main/zzlive", TE),
                ("apalache", "main/zzlive", NC),
            ],
            expect(1, 4, 0),
        ),
        (
            "tu",
            Some(CE),
            Some(CE),
            None,
            Some(("900913", "timeout")),
            vec![
                ("symbolic", "main/zzlive", TO),
                ("apalache", "main/zzlive", NC),
            ],
            expect(0, 4, 1),
        ),
    ];
    for (name, bad, live, apalache, z3, actual, expect) in &rows {
        if z3.is_some() != child {
            continue;
        }
        let run = parity_symbolic(
            &temporary.0,
            &table_model(*bad, *live),
            *apalache,
            *z3,
            &["--timeout", "60"],
        );
        let also = [&actual[..], clean].concat();
        check_row(name, &run, expect, &also, &mut failures);
    }
    if child {
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
        return;
    }
    let run = parity_symbolic(
        &temporary.0,
        &table_model(Some(CE), Some(CE)),
        Some(("zzbad", "oom")),
        None,
        &["--timeout", "60", "--property", "zzbad"],
    );
    check_row(
        "none_definite",
        &run,
        &expect(1, 0, 1),
        &bad(CE, TO),
        &mut failures,
    );
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}
