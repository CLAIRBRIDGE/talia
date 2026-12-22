use super::closure::{accepts, refuses};
use super::*;

fn hole_refused(spec: &str, mid: &str) {
    let place = format!("{}:5:1", fixture(&format!("{mid}.tla")).display());
    refuses(
        spec,
        &[&format!(
            "{place}: not valid TLA+ (a check of TLC's parser SANY rejects it): Level error in instantiating module 'Round3HoleLib':\n\
             The level of the expression or operator substituted for 'Op' \n\
             must be at most 0."
        )],
    );
}

#[test]
fn hole_is_refused_with_the_level_error_of_tlc() {
    hole_refused("Round3Hole", "Round3HoleMid");
}

#[test]
fn hole2_is_refused_with_the_level_error_of_tlc() {
    hole_refused("Round3Hole2", "Round3Hole2Mid");
}

fn equal_one(spec: &str) {
    if tlc_available(spec) {
        assert_equal(spec, &format!("{spec}.cfg"), &[("Inv", "holds", Some(1))]);
    }
}

#[test]
fn instance_constant_level_control_agrees() {
    for spec in [
        "Round3LevelConstant",
        "Round3LevelIgnored",
        "Round3LevelCustom",
    ] {
        accepts(spec, "invariant inv");
        equal_one(spec);
    }
}

#[test]
fn nonlocal_omitted_substitution_agrees() {
    accepts("Round3LocPublic", "invariant inv");
    equal_one("Round3LocPublic");
}

#[test]
fn local_instance_omitted_substitution_is_refused() {
    refuses(
        "Round3LocInstance",
        &[
            "Round3LocInstanceMid.tla:4:1:",
            "the omitted substitution for a can mean the name a that the LOCAL INSTANCE Round3LocExport brings into Round3LocInstanceMid; the importer does not resolve a LOCAL name for an INSTANCE yet",
        ],
    );
}

#[test]
fn local_let_keeps_its_existing_refusal() {
    refuses(
        "Round3LocLet",
        &["Round3LocLetMid.tla:4:13", "LET with INSTANCE"],
    );
}

#[test]
fn unused_measure_body_is_not_inferred() {
    for spec in ["Round3UnusedFold", "Round3UnusedBadBody"] {
        accepts(spec, "invariant inv");
        equal_one(spec);
    }
}

fn emitted(spec: &str) -> String {
    let out = new_folder(spec);
    let output = talia(&[
        "import",
        fixture(&format!("{spec}.tla")).to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap();
    std::fs::remove_dir_all(out).unwrap();
    text.lines()
        .filter(|line| !line.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n")
        .replace(spec, "Isolation")
}

#[test]
fn unused_measure_inference_is_isolated() {
    assert_eq!(
        emitted("Round3IsolationBase"),
        emitted("Round3IsolationMeasured")
    );
    for spec in ["Round3IsolationBase", "Round3IsolationMeasured"] {
        equal_one(spec);
    }
}

#[test]
fn measure_cfg_constant_is_refused() {
    refuses(
        "Round3MeasureCfg",
        &[
            "Round3MeasureCfg.types:1:14:",
            "the measure N of F reads no parameter of F, so it has the same value at each self-call",
        ],
    );
}

#[test]
fn measure_builtin_unchanged_is_refused() {
    refuses(
        "Round3MeasureLen",
        &[
            "Round3MeasureLen.types:1:14:",
            "the measure Len(s) of F reads only s, and each self-call passes s on unchanged",
        ],
    );
}

#[test]
fn reached_body_error_precedes_nonrecursive_measure() {
    refuses("Round3BodyError", &["Round3BodyError.tla:5:", "Missing"]);
}

#[test]
fn unused_measure_operator_parameter_is_left_out() {
    accepts("Round3UnusedOpMeasure", "invariant inv");
    equal_one("Round3UnusedOpMeasure");
}

#[test]
fn unused_higher_order_constant_measure_is_refused() {
    refuses(
        "Round3UnusedFixedFold",
        &[
            "Round3UnusedFixedFold.types:1:18:",
            "the measure 3 of FoldL reads no parameter of FoldL, so it has the same value at each self-call",
        ],
    );
}
