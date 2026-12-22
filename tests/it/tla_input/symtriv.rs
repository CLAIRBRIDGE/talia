use super::*;

fn import(root: &str, cfg: &str) -> (Output, PathBuf) {
    let out = new_folder(&format!("symtriv-{cfg}"));
    let tla = fixture(&format!("symtriv/{root}.tla"));
    let cfg_path = fixture(&format!("symtriv/{cfg}.cfg"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg_path.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    (output, out)
}

#[test]
fn symtriv_sets_of_one_element_drop_the_symmetry_with_a_note() {
    let (output, out) = import("SymOne", "SymOneSmall");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    let note = format!(
        "{}:9:10: SYMMETRY Sym is not written: each set under Permutations has at most one element (Acc has 1, Val has 1), so its only permutation is the identity and TLC's reduction merges no states",
        fixture("symtriv/SymOneSmall.cfg").display()
    );
    assert!(stderr.contains(&note), "expected {note:?} in {stderr}");
    let text = std::fs::read_to_string(out.join("SymOne.tal")).unwrap();
    let _ = std::fs::remove_dir_all(&out);
    assert!(!text.contains("symmetric"), "{text}");
}

#[test]
fn symtriv_a_set_of_two_elements_keeps_the_refusal() {
    let (output, out) = import("SymOne", "SymOneBig");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    let expected = format!(
        "{}:12:17: not supported by talia import yet: a model value of a SYMMETRY set named in the model (Talia rejects it under symmetry; TLC accepts it, and its reduction may then miss states)",
        fixture("symtriv/SymOne.tla").display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}
