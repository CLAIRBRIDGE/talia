use super::*;

const CHOOSE: &str = "CHOOSE with a condition that can reach a place where TLC stops (TLC tests the elements in order and stops at the first that holds; Talia's pick tests every element)";
const QUANT: &str = "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops (TLC tests the elements in its order and stops at the first that decides; Talia would test them in another order)";

fn refused(cfg: &str, root: &str, place: &str, reason: &str) {
    let out = new_folder(&format!("stopproof-{cfg}"));
    let tla = fixture(&format!("stopproof/{root}.tla"));
    let cfg_path = fixture(&format!("stopproof/{cfg}.cfg"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg_path.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{cfg}: {stderr}");
    let expected = format!(
        "{}:{place}: not supported by talia import yet: {reason}",
        tla.display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}

#[test]
fn stop_proof_a_mod_key_outside_the_domain_is_refused() {
    refused("ModShort", "ModShort", "8:9", CHOOSE);
}

#[test]
fn stop_proof_a_primed_let_name_loses_the_domain() {
    refused("PrimeLet", "PrimeLet", "9:11", CHOOSE);
}

#[test]
fn stop_proof_a_field_outside_the_domain_is_refused() {
    refused("SetOutside", "SetOutside", "11:26", QUANT);
}

#[test]
fn stop_proof_a_strict_or_empty_extreme_is_refused() {
    refused("MinStrictStrict", "MinStrict", "12:12", CHOOSE);
    refused("MinStrictEmpty", "MinStrict", "13:11", CHOOSE);
}
