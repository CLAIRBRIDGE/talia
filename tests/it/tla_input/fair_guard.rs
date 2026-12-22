use super::*;

fn import(root: &str, cfg: &str) -> (Option<i32>, String, Option<String>) {
    let out = new_folder(&format!("fairguard-{cfg}"));
    let tla = fixture(&format!("fairguard/{root}.tla"));
    let cfg_path = fixture(&format!("fairguard/{cfg}.cfg"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg_path.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    let text = std::fs::read_to_string(out.join(format!("{root}.tal"))).ok();
    (output.status.code(), stderr, text)
}

fn refused(root: &str, cfg: &str, file: &str, place: &str, message: &str) {
    let (code, stderr, text) = import(root, cfg);
    assert_eq!(code, Some(2), "{cfg}: {stderr}");
    let expected = format!(
        "{}:{place}: not supported by talia import yet: {message}",
        fixture(&format!("fairguard/{file}")).display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(text.is_none(), "a refused import wrote a .tal file");
}

fn warning(root: &str, line: u32, name: &str) -> String {
    format!(
        "warning: {}:{line}: the spec makes {name} fair, and Next does not take {name} as a whole alternative.\n  A property can hold here only because no fair behavior exists.",
        fixture(&format!("fairguard/{root}.tla")).display()
    )
}

#[test]
fn fair_guard_fairness_behind_a_guard_is_a_premise_of_the_property() {
    let (code, stderr, text) = import("FairGuard", "FairGuardUp");
    assert_eq!(code, Some(0), "{stderr}");
    assert!(stderr.contains(&warning("FairGuard", 12, "A")), "{stderr}");
    let text = text.unwrap();
    assert!(text.contains("spec main {\n  fair up\n}"), "{text}");
    assert!(!text.contains("fair a"), "{text}");
    assert!(
        text.contains("=> always { eventually { x' != x && (x >= 2 && x' == x + 1 && y' == y) } })) => (eventually { x == 3 })"),
        "{text}"
    );
}

#[test]
fn fair_guard_each_moved_formula_has_its_warning() {
    let (code, stderr, _) = import("FairGuardLet", "FairGuardLet");
    assert_eq!(code, Some(0), "{stderr}");
    assert!(
        stderr.contains(&warning("FairGuardLet", 9, "Up")),
        "{stderr}"
    );
    assert!(
        stderr.contains(&warning("FairGuardLet", 9, "A")),
        "{stderr}"
    );
    let (code, stderr, _) = import("FairGuardArg", "FairGuardArg");
    assert_eq!(code, Some(0), "{stderr}");
    assert!(
        stderr.contains(&warning("FairGuardArg", 11, "A")),
        "{stderr}"
    );
    let (code, stderr, text) = import("FairGuardConst", "FairGuardConst");
    assert_eq!(code, Some(0), "{stderr}");
    assert!(
        stderr.contains(&warning("FairGuardConst", 10, "A(3)")),
        "{stderr}"
    );
    assert!(text.unwrap().contains("fair a(1)"));
}

#[test]
fn fair_guard_a_premise_that_no_part_needs_is_not_written() {
    for (cfg, line) in [("PremStopInv", 25), ("PremStopBox", 25), ("PremInit", 12)] {
        let (code, stderr, text) = import("FairPrem", cfg);
        assert_eq!(code, Some(0), "{cfg}: {stderr}");
        let note = format!(
            "note: {}:{line}:59: this fairness is not written: no PROPERTY of the cfg has a part that TLC checks under fairness, so TLC does not evaluate it",
            fixture("fairguard/FairPrem.tla").display()
        );
        assert!(stderr.contains(&note), "{cfg}: {stderr}");
        let import_lines = crate::support::without_gate(&stderr);
        assert!(!import_lines.contains("warning:"), "{cfg}: {stderr}");
        assert!(!text.unwrap().contains("eventually"), "{cfg}");
    }
}

#[test]
fn fair_guard_a_formula_of_an_instanced_module_is_refused() {
    refused(
        "FairGuardInst",
        "FairGuardInst",
        "FairGuardInner.tla",
        "7:49",
        "fairness on I!A, which the next-state relation calls only behind a condition that is not part of I!A (TLC's ENABLED is of I!A alone; Talia's fair is of the step's I!A transitions)",
    );
}

#[test]
fn fair_guard_the_premise_route_refuses_with_its_reason() {
    let premise = "checked as a premise of each temporal PROPERTY";
    refused(
        "FairPrem",
        "PremStopLive",
        "FairPrem.tla",
        "23:21",
        &format!(
            "fairness on B of the spec at FairPrem.tla:25:59, {premise}: a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved"
        ),
    );
    refused(
        "FairPrem",
        "PremIf",
        "FairPrem.tla",
        "29:6",
        &format!(
            "fairness on C of the spec at FairPrem.tla:31:59, {premise}: IF around primed variables in the fair action"
        ),
    );
    refused(
        "FairFam",
        "FairFamNone",
        "FairFam.tla",
        "12:38",
        &format!(
            "fairness on A(i) of the spec at FairFam.tla:12:49, {premise}: the fairness family domain {{}} is not proved non-empty"
        ),
    );
    refused(
        "FairSym",
        "FairSymS",
        "FairSymS.cfg",
        "3:10",
        &format!(
            "fairness of the spec at FairSym.tla:10:61, {premise}: SYMMETRY is not supported with it; TLC's symmetry reduction is unsound for liveness"
        ),
    );
    refused(
        "FairSym",
        "FairSymV",
        "FairSymV.cfg",
        "3:6",
        &format!(
            "fairness of the spec at FairSym.tla:10:61, {premise}: VIEW is not supported with it; TLC's reduced liveness graph is not reproduced"
        ),
    );
    refused(
        "FairCap",
        "FairCap9",
        "FairCap.tla",
        "10:61",
        &format!(
            "fairness of the spec at FairCap.tla:10:61, {premise}: more than 8 moved fairness instances; each one doubles the liveness check, and the import stops at 8"
        ),
    );
}

#[test]
fn fair_guard_fairness_on_a_formula_the_step_does_not_name_is_refused() {
    refused(
        "FairUnset",
        "FairUnset",
        "FairUnset.tla",
        "10:43",
        "fairness on a formula that is not built from the actions of Next (census TMP4)",
    );
}

#[test]
fn fair_guard_routes_that_the_proof_does_not_count_are_not_fair() {
    let premise = "checked as a premise of each temporal PROPERTY: a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved";
    refused(
        "FairProof",
        "FairProofSet",
        "FairProof.tla",
        "14:14",
        &format!("fairness on A(i) of the spec at FairProof.tla:25:53, {premise}"),
    );
    refused(
        "FairProof",
        "FairProofEmpty",
        "FairProof.tla",
        "28:59",
        &format!("fairness on A(i) of the spec at FairProof.tla:28:54, {premise}"),
    );
    refused(
        "FairProof",
        "FairProofFirst",
        "FairProof.tla",
        "27:46",
        "fairness on a formula that is not built from the actions of Next (census TMP4)",
    );
    let (code, stderr, text) = import("FairProof", "FairProofTwice");
    assert_eq!(code, Some(0), "{stderr}");
    assert!(
        stderr.contains(&warning("FairProof", 29, "B(i, j)")),
        "{stderr}"
    );
    let text = text.unwrap();
    assert!(!text.contains("fair b"), "{text}");
}

#[test]
fn fair_guard_routes_that_the_proof_counts_are_taken() {
    for (cfg, clause) in [
        ("FairProofBinder", "fair a\n"),
        ("FairProofOne", "fair c\n"),
    ] {
        let (code, stderr, text) = import("FairProof", cfg);
        assert_eq!(code, Some(0), "{cfg}: {stderr}");
        let text = text.unwrap();
        assert!(
            text.contains(clause),
            "{cfg}: {clause:?} expected in {text}"
        );
    }
}
