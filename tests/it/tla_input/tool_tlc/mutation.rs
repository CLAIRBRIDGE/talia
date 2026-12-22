use super::*;

#[cfg(unix)]
mod isolation;
#[cfg(unix)]
#[cfg(feature = "test-hooks")]
mod process;

const QUANT: &str = "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops";
const WRITE: &str = "a value written to a primed variable before a later condition of the same action, where the value can reach a place where TLC stops";
const GUARD: &str = "a \\/ or \\E in a condition of an action that TLC reads before every primed variable has a value, where a part after the first can reach a place where TLC stops";
const INIT_WRITE: &str = "a value written to a variable in Init before a later condition of Init, where the value can reach a place where TLC stops";

pub(super) fn assert_each_refused(spec: &str, cases: &[(&str, &str, &str)]) {
    let tla = fixture(&format!("{spec}.tla"));
    for (suffix, place, construct) in cases {
        let cfg = fixture(&format!("{spec}{suffix}.cfg"));
        let out = new_folder(&format!("{spec}{suffix}"));
        let output = talia(&[
            "import",
            tla.to_str().unwrap(),
            "--cfg",
            cfg.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
        ]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{spec}{suffix}: {stderr}");
        let expected = format!(
            "{}:{place}: not supported by talia import yet: {construct}",
            tla.display()
        );
        assert!(
            stderr.contains(&expected),
            "{spec}{suffix}: expected {expected:?} in {stderr}"
        );
        assert!(!out.exists(), "a refused import wrote {}", out.display());
    }
}

#[test]
fn field_reads_that_no_fact_makes_safe_are_refused() {
    assert_each_refused(
        "RefuseMutFacts",
        &[
            ("Changed", "17:22", QUANT),
            ("Other", "19:20", QUANT),
            ("Else", "21:19", QUANT),
            ("Later", "23:20", QUANT),
            ("Filter", "25:21", QUANT),
        ],
    );
}

#[test]
fn tlc_errors_that_no_proof_makes_safe_are_refused() {
    assert_each_refused(
        "RefuseMutKeys",
        &[
            ("Falses", "42:21", QUANT),
            ("Macro", "41:9", QUANT),
            ("Index", "45:20", QUANT),
            ("DivConst", "46:23", QUANT),
            ("TailEmpty", "47:24", QUANT),
            ("PickEmpty", "48:24", QUANT),
            ("NotEmptyOther", "49:28", QUANT),
            ("SameOther", "51:24", QUANT),
            ("KeyAll", "53:29", QUANT),
            ("EnumSome", "54:23", QUANT),
            ("KeyUnknown", "55:35", QUANT),
            ("TwoDomains", "56:26", QUANT),
            ("SameValue", "57:24", QUANT),
            ("UnionPart", "58:24", QUANT),
            ("EqualEnd", "59:23", QUANT),
        ],
    );
}

#[test]
fn orders_that_differ_from_tlc_are_refused() {
    assert_each_refused(
        "RefuseMutOrder",
        &[("Sets", "14:19", QUANT), ("Enum", "15:19", QUANT)],
    );
    assert_each_refused("RefuseMutOption", &[("", "15:8", QUANT)]);
}

#[test]
fn conditions_after_a_write_that_can_stop_are_refused() {
    assert_each_refused(
        "RefuseMutWrite",
        &[("NextOr", "13:17", WRITE), ("NextDef", "15:18", WRITE)],
    );
    assert_each_refused("RefuseMutInit", &[("", "10:14", INIT_WRITE)]);
}

#[test]
fn guards_that_tlc_tries_part_by_part_are_refused() {
    assert_each_refused(
        "RefuseMutGuard",
        &[
            ("NextBetween", "14:33", GUARD),
            ("NextExists", "15:18", GUARD),
            ("NextNamed", "12:12", GUARD),
        ],
    );
}

#[test]
fn shapes_that_some_write_does_not_give_are_refused() {
    for (spec, place) in [
        ("RefuseMutShapeIf", "11:18"),
        ("RefuseMutShapeMeet", "13:18"),
        ("RefuseMutShapeLost", "12:18"),
        ("RefuseMutShapeMember", "11:18"),
        ("RefuseMutShapeInit", "11:35"),
        ("RefuseMutShapeClosed", "12:18"),
    ] {
        assert_each_refused(spec, &[("", place, QUANT)]);
    }
}

#[test]
fn a_union_with_typed_model_values_gets_no_sum() {
    assert_each_refused(
        "RefuseMutTyped",
        &[(
            "",
            "8:18",
            "one value has two kinds: a model value and an integer (typing class T2)",
        )],
    );
}
