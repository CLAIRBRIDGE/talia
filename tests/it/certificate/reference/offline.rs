use super::tool_lean::wide::{shape_of, temporal_jobs};
use super::tool_lean::{TRACE_KIND, TRACE_REFUSED_JOB, coverage_reason};
use super::*;

#[test]
fn an_unplaced_trace_is_a_finding() {
    let reference = RefRun {
        states: Some(3),
        jobs: BTreeMap::from([
            ("small".to_string(), ("Counterexample".to_string(), vec![])),
            ("odd".to_string(), ("refused(a record)".to_string(), vec![])),
        ]),
        pairs: BTreeMap::new(),
        all: None,
        failed: None,
    };
    let cases = [
        ("small", None, "TRACE NOT CHECKED"),
        ("small", Some("job"), "TRACE NOT CHECKED"),
        ("small", Some("evaluation"), "TRACE NOT CHECKED"),
        ("small", Some("model"), "TRACE NOT CHECKED"),
        ("small", Some("induction"), "TRACE NOT CHECKED"),
        ("small", Some("import"), "TRACE NOT CHECKED"),
        ("small", Some("no-such-class"), "TRACE NOT CHECKED"),
        ("small", Some("temporal"), TRACE_KIND),
        ("small", Some("lasso"), TRACE_KIND),
        ("small", Some("types-ranges"), TRACE_KIND),
        ("odd", Some("job"), TRACE_REFUSED_JOB),
        ("odd", Some("evaluation"), TRACE_REFUSED_JOB),
        ("odd", Some("depth"), TRACE_REFUSED_JOB),
    ];
    for (job, class, wanted) in cases {
        let got = coverage_reason(job, class, &reference);
        assert!(got.starts_with(wanted), "{job}, {class:?}: {got}");
    }
}

#[test]
fn the_shapes_of_a_temporal_property_are_told_apart() {
    for (body, shape) in [
        (
            "{ always { eventually { turn } } }",
            "always eventually step",
        ),
        (
            "{ eventually { always { y' == y } } }",
            "eventually always step",
        ),
        ("{ always { y < 4 } }", "always"),
        ("{ eventually { y == 3 } }", "eventually"),
        ("{ always { y == 1 => eventually { y == 3 } } }", "leads-to"),
        ("{ always { a } || eventually { b } }", "always"),
    ] {
        assert_eq!(shape_of(body), shape, "{body}");
    }
    let text =
        "temporal a { always { y < 4 } }\nstate y: 0..1\ntemporal b { eventually { y == 1 } }\n";
    assert_eq!(
        temporal_jobs(text),
        vec![("a".to_string(), "always"), ("b".to_string(), "eventually")]
    );
}
