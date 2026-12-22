use super::*;

#[test]
fn subact_a_bracket_inside_a_property_keeps_the_refusal() {
    let out = new_folder("subact-SubProp");
    let tla = fixture("subact/SubProp.tla");
    let cfg = fixture("subact/SubProp.cfg");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    let expected = format!(
        "{}:8:10: not supported by talia import yet: a temporal formula inside an expression",
        tla.display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}
