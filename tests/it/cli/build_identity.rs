use std::process::Command;

#[test]
fn the_binary_under_test_has_the_features_of_this_test_build() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("--version")
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(
        text.contains("features: test-hooks"),
        cfg!(feature = "test-hooks"),
        "the talia under test is not the one of this test build: {text}"
    );
}
