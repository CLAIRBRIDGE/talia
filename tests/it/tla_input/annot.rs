use super::*;

const CFG: &str = "CONSTANT Node = {n1, n2}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

fn spec(a: &str, b: &str, c: &str) -> String {
    format!(
        "---- MODULE Spec ----\nEXTENDS Naturals\nCONSTANT Node\n{a}VARIABLES x, leader\n{b}\
         Send(p, d) == x' = p + d /\\ UNCHANGED leader\nInit == x = 0 /\\ leader = 0\n{c}\
         Next == \\E m \\in 1..2 : Send(m, 1)\nInv == x < 10\n====\n"
    )
}

fn import(label: &str, tla: &str, types: Option<&str>) -> (Option<i32>, String, String) {
    let folder = new_folder(&format!("annot-{label}"));
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("Spec.tla"), tla).unwrap();
    std::fs::write(folder.join("Spec.cfg"), CFG).unwrap();
    if let Some(types) = types {
        std::fs::write(folder.join("Spec.types"), types).unwrap();
    }
    let out = folder.join("out");
    let output = talia(&[
        "import",
        folder.join("Spec.tla").to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let text = std::fs::read_to_string(out.join("Spec.tal")).unwrap_or_default();
    let _ = std::fs::remove_dir_all(&folder);
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
        text,
    )
}

fn refused(label: &str, tla: &str, types: Option<&str>, expected: &str) {
    let (code, stderr, text) = import(label, tla, types);
    assert_eq!(code, Some(2), "{stderr}");
    assert!(
        stderr.contains(expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(text.is_empty(), "a refused import wrote {text}");
}

fn in_file(label: &str, line: &str, expected: &str) {
    refused(label, &spec("", "", ""), Some(line), expected);
}

#[test]
fn a_comment_and_a_types_line_that_agree_import() {
    let (code, stderr, text) = import("agree", &spec("\\* @talia: Int\n", "", ""), Some("x: Int"));
    assert_eq!(code, Some(0), "{stderr}");
    assert!(!text.is_empty());
}

#[test]
fn an_annotation_decides_a_type_that_inference_cannot_tell() {
    let annotated = std::fs::read_to_string(fixture("Annot.tla")).unwrap();
    let bare: String = annotated
        .lines()
        .filter(|line| !line.contains("@talia"))
        .map(|line| format!("{line}\n"))
        .collect::<String>()
        .replace("MODULE Annot ", "MODULE Spec ")
        .replace("Empty == seen = {}", "Empty == seen = {}\nInv == Empty");
    let (code, stderr, _) = import("bare", &bare, None);
    assert_eq!(code, Some(2), "{stderr}");
    assert!(stderr.contains("inference cannot tell"), "{stderr}");
    let out = new_folder("annot-named");
    let output = talia(&[
        "import",
        fixture("Annot.tla").to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = std::fs::read_to_string(out.join("Annot.tal")).unwrap();
    let _ = std::fs::remove_dir_all(&out);
    assert!(text.contains("type Server {"), "{text}");
}

#[test]
fn a04_a_syntax_error_in_a_type() {
    in_file(
        "a04",
        "leader: Option()",
        "Spec.types:1:16: expected a type after \"Option(\", found \")\"",
    );
}

#[test]
fn a05_an_unknown_name_in_a_type() {
    in_file(
        "a05",
        "x: Set(Nodes)",
        "Spec.types:1:8: unknown type Nodes. Spec.tla has the CONSTANT Node.",
    );
}

#[test]
fn a18_a_type_declaration_with_the_name_of_a_constant() {
    in_file(
        "a18",
        "type Node = A | B",
        "Spec.types:1:6: Node is the CONSTANT Node; a type declaration cannot have that name.",
    );
    in_file(
        "a08",
        "type Msg = A | A",
        "Spec.types:1:16: the type Msg has two constructors A. Keep one.",
    );
}

#[test]
fn a22_a_range_bound_that_reads_a_variable() {
    in_file(
        "a22",
        "x: 0..x",
        "Spec.types:1:7: the range 0..x reads the VARIABLE x. A range bound may read CONSTANTs and integers only.",
    );
}

#[test]
fn a02_a19_a20_a_types_line_that_names_nothing_here() {
    in_file(
        "a02",
        "y: Int",
        "Spec.types:1:1: y names nothing in Spec.tla. There is no VARIABLE, CONSTANT or operator y. Did you mean x?",
    );
    in_file(
        "a19",
        "Send.helper: Int",
        "Spec.types:1:1: Send.helper is a LET definition. Annotate it with a comment above its definition.",
    );
    in_file(
        "a20",
        "Paxos!ballot: Int",
        "Spec.types:1:1: Paxos!ballot is in the module Paxos. Put its type in Paxos.types or in a comment in Paxos.tla.",
    );
}

#[test]
fn a01_two_different_types_for_one_target() {
    let (code, stderr, _) = import("a01", &spec("\\* @talia: Int\n", "", ""), Some("x: Bool"));
    assert_eq!(code, Some(2), "{stderr}");
    assert!(
        stderr.contains("Spec.tla:4:12: x has two types: Int here and Bool at "),
        "{stderr}"
    );
    assert!(stderr.contains("Spec.types:1:1. Keep one."), "{stderr}");
}

#[test]
fn a03_a14_a15_a16_a_comment_in_the_wrong_place() {
    refused(
        "a03",
        &spec("\\* @talia: Int\n\n", "", ""),
        None,
        "Spec.tla:4:1: this @talia: comment is not directly above a VARIABLE, CONSTANT or operator definition.",
    );
    refused(
        "a14",
        &spec(
            "",
            "",
            "Big == x <\n         \\* @talia: Int\n         10\n",
        ),
        None,
        "Spec.tla:8:10: a cast is written (* @talia: T *) before a single value.",
    );
    refused(
        "a15",
        &spec(
            "",
            "",
            "Pick == \\E\n          \\* @talia: Int\n          m \\in 1..2 : m > x\n",
        ),
        None,
        "Spec.tla:8:11: m is a bound variable. Its type is the element type of its domain. Annotate its domain.",
    );
    refused(
        "a16",
        &spec(
            "",
            "\\* @talia: (n: Int) -> Int\nRECURSIVE F(_)\nF(n) == IF n = 0 THEN 0 ELSE F(n - 1)\n",
            "",
        ),
        None,
        "Spec.tla:5:1: put the @talia: comment above the definition of F (line 7), not above RECURSIVE.",
    );
}

#[test]
fn a17_a_signature_with_other_parameter_names() {
    refused(
        "a17",
        &spec("", "\\* @talia: (p: Int, v: Int)\n", ""),
        None,
        "Spec.tla:5:12: Send has the parameters (p, d). The annotation names (p, v).",
    );
}

#[test]
fn a06_a_declared_type_that_inference_contradicts_stops_at_the_annotation() {
    refused(
        "a06",
        &spec("\\* @talia: Bool\n", "", ""),
        None,
        "Spec.tla:4:12: x has the declared type Bool, and the spec gives it an integer",
    );
}

#[test]
fn forms_whose_value_mapping_is_not_built_are_refused() {
    refused(
        "let",
        &spec(
            "",
            "",
            "Twice == LET\n          \\* @talia: Int\n          y == x + x\n        IN y\n",
        ),
        None,
        "Spec.tla:8:11: not supported by talia import yet: a @talia: comment above the LET definition y",
    );
}

#[test]
fn a08_a12_two_constructors_that_claim_one_value() {
    in_file(
        "a08tag",
        "type Msg = Prepare(bal: Int) as \"1a\" | Retry(bal: Int, n: Int) as \"1a\" by tag type",
        "Spec.types:1:40: Prepare and Retry both have the tag \"1a\" in the field type.",
    );
    in_file(
        "a08fields",
        "type P = A(x: Int, y: Int) | B(y: Int, x: Int) by fields",
        "Spec.types:1:30: A and B both have the fields x, y. \"by fields\" needs a different field set for each constructor.",
    );
    in_file(
        "a08position",
        "type Args = Get(k: Int, v: Int) | Put(a: Int, b: Int) by position",
        "Spec.types:1:35: Get and Put both have 2 positions. \"by position\" needs a different length for each constructor.",
    );
    in_file(
        "a08fieldless",
        "type Ctl = Rdy as \"r\" | Busy as \"r\"",
        "Spec.types:1:25: Rdy and Busy both stand for the TLA+ value \"r\".",
    );
    in_file(
        "a12",
        "type Location = AtFloor(Int) | Level(Int)",
        "Spec.types:1:32: AtFloor(Int) and Level(Int) both hold integers. \"by kind\" needs one constructor for each kind.",
    );
    in_file(
        "a12models",
        "type Who = A(Node) | B(Node)",
        "Spec.types:1:22: A(Node) and B(Node) both hold model values of Node. \"by kind\" needs one constructor for each kind.",
    );
    in_file(
        "nodefault",
        "type M = A(x: Int) | B(Int)",
        "Spec.types:1:6: the type M has constructors with named fields and constructors without them. Write the mapping: by tag F, by fields, by position or by kind.",
    );
    in_file(
        "a12control",
        "type Location = AtFloor(Int) | Named(String)",
        "Spec.types:1:6: not supported by talia import yet: the type declaration Location: TLC stops when it compares a value of AtFloor with a value of Named",
    );
}
