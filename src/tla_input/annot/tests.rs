use super::{Annotation, Form, Mapping, Payload, parse_comment, parse_entry};
use crate::tla_input::Place;

fn comment(body: &str) -> Annotation {
    parse_comment(body, &Place::new("E.tla", 3, 3))
        .expect("a @talia comment")
        .unwrap_or_else(|error| panic!("{error}"))
        .0
}

fn entry(line: &str) -> (Option<String>, Annotation) {
    let entry = parse_entry("E.types", 1, line)
        .expect("an entry")
        .unwrap_or_else(|error| panic!("{error}"));
    (entry.name.map(|(name, _)| name), entry.annotation)
}

fn both(comment_text: &str, line: &str, name: &str, shown: &str) {
    let from_comment = comment(comment_text);
    let (entry_name, from_file) = entry(line);
    assert_eq!(entry_name.as_deref(), Some(name));
    assert_eq!(from_comment.to_string(), shown);
    assert_eq!(from_file.to_string(), shown);
}

#[test]
fn each_form_of_section_3_3_reads_in_both_places() {
    both(
        " @talia: Option(Node)",
        "leader: Option(Node)",
        "leader",
        "Option(Node)",
    );
    both(
        " @talia: Map(Proc, 0..3)",
        "num: Map(Proc, 0..3)",
        "num",
        "Map(Proc, 0..3)",
    );
    both(
        " @talia: Map(String, String)",
        "T: Map(String, String)",
        "T",
        "Map(String, String)",
    );
    both(" @talia: 0..MaxBal", "bal: 0..MaxBal", "bal", "0..MaxBal");
    both(
        " @talia: Set(Server)",
        "Node: Set(Server)",
        "Node",
        "Set(Server)",
    );
    both(" @talia: Set(Party)", "H: Set(Party)", "H", "Set(Party)");
    both(
        " @talia: (p: Proc, d: Val) -> Bool",
        "Send(p: Proc, d: Val) -> Bool",
        "Send",
        "(p: Proc, d: Val) -> Bool",
    );
    both(
        " @talia: (self: Proc)",
        "Li3a(self: Proc)",
        "Li3a",
        "(self: Proc)",
    );
    let decl = "type Message = Prepare(bal: Int) | Promise(acc: Node, bal: Int)";
    assert_eq!(comment(&format!(" @talia {decl}")).to_string(), decl);
    assert_eq!(entry(decl).1.to_string(), decl);
    assert!(matches!(comment(" @talia none"), Annotation::None(None)));
    assert!(matches!(entry("none NoNode").1, Annotation::None(Some(name)) if name == "NoNode"));
}

#[test]
fn the_other_forms_of_the_grammar_read() {
    let shown = |line: &str| entry(line).1.to_string();
    assert_eq!(shown("x: Node?"), "Option(Node)");
    assert_eq!(shown("x: (Int, Bool, String)"), "(Int, Bool, String)");
    assert_eq!(
        shown("x: [a: Int, b: List(Bool)]"),
        "[a: Int, b: List(Bool)]"
    );
    assert_eq!(shown("x: fn(Int, Int) -> Bool"), "fn(Int, Int) -> Bool");
    assert_eq!(shown("x: (N-1)..N*2  # a comment"), "N-1..N*2");
    assert_eq!(shown("F() -> Int"), "() -> Int");
    assert_eq!(shown("F(Int) -> Int"), "(Int) -> Int");
    assert_eq!(shown("x: Box(Int)"), "Box(Int)");
    let Annotation::TypeDecl(decl) =
        entry("type Loc(a) = Floor(Int) as 0 | Car(a) | Off as \"off\" by kind").1
    else {
        panic!("a type declaration")
    };
    assert_eq!(decl.params, ["a"]);
    assert_eq!(decl.mapping, Some(Mapping::Kind));
    assert!(matches!(decl.ctors[0].payload, Payload::One(_)));
    assert_eq!(decl.ctors[0].value.as_deref(), Some("0"));
    assert_eq!(decl.ctors[2].value.as_deref(), Some("\"off\""));
    let Annotation::TypeDecl(decl) = entry("type M = A(t: Int) | B(t: Int) by tag t").1 else {
        panic!("a type declaration")
    };
    assert_eq!(decl.mapping, Some(Mapping::Tag("t".into())));
    assert!(parse_entry("E.types", 1, "   ").is_none());
    assert!(parse_entry("E.types", 1, "# only a comment").is_none());
    assert!(parse_comment(" an ordinary comment", &Place::new("E.tla", 1, 3)).is_none());
    assert!(parse_comment(" @type: Int;", &Place::new("E.tla", 1, 3)).is_none());
}

#[test]
fn places_are_those_of_the_file() {
    let (annotation, at) = parse_comment(" @talia: Set(Int)", &Place::new("E.tla", 7, 3))
        .unwrap()
        .unwrap();
    assert_eq!(at.to_string(), "E.tla:7:12");
    let Annotation::Type(ty) = annotation else {
        panic!("a type")
    };
    let Form::Set(inner) = &ty.form else {
        panic!("a set")
    };
    assert_eq!(inner.at.to_string(), "E.tla:7:16");
    let (_, at) = parse_comment(" @talia:\n   Int ", &Place::new("E.tla", 2, 3))
        .unwrap()
        .unwrap();
    assert_eq!(at.to_string(), "E.tla:3:4");
}

#[test]
fn a_syntax_error_names_its_place_and_what_was_expected() {
    let error = |line: &str| {
        parse_entry("E.types", 3, line)
            .unwrap()
            .unwrap_err()
            .to_string()
    };
    assert_eq!(
        error("leader: Option()"),
        "E.types:3:16: expected a type after \"Option(\", found \")\""
    );
    assert_eq!(
        error("leader: Map(Int)"),
        "E.types:3:16: expected \",\" after \"Map(Int\", found \")\""
    );
    assert_eq!(
        error("leader"),
        "E.types:3:7: expected \":\" after \"leader\", found the end of the line"
    );
    assert_eq!(
        error("x: Int Bool"),
        "E.types:3:8: expected the end of the line after \"x: Int\", found \"Bool\""
    );
    assert_eq!(
        error("x: 0..y.z"),
        "E.types:3:8: expected the end of the line after \"x: 0..y\", found \".\""
    );
    let comment_error = parse_comment(" @talia: Set(", &Place::new("E.tla", 4, 3))
        .unwrap()
        .unwrap_err()
        .to_string();
    assert_eq!(
        comment_error,
        "E.tla:4:16: expected a type after \"Set(\", found the end of the comment"
    );
}

#[test]
fn decreases_has_the_same_tla_payload_in_both_places() {
    for measure in [
        "hi - lo",
        "n \\div 2",
        "IF n # 0 THEN Cardinality(S \\ {n}) ELSE 0",
    ] {
        both(
            &format!(" @talia: decreases {measure}"),
            &format!("Count: decreases {measure}"),
            "Count",
            &format!("decreases {measure}"),
        );
    }
    assert!(
        parse_entry("E.types", 5, "Count: decreases")
            .unwrap()
            .is_err()
    );
    assert!(parse_entry("E.types", 5, " # Count: decreases n").is_none());
}

#[test]
fn decreases_keeps_the_payload_place_separate_from_the_entry() {
    let entry = parse_entry("E.types", 5, "    Count: decreases TRUE")
        .unwrap()
        .unwrap();
    assert_eq!(entry.at.to_string(), "E.types:5:5");
    let Annotation::Decreases(text, at) = entry.annotation else {
        panic!("a measure")
    };
    assert_eq!(text, "TRUE");
    assert_eq!(at.to_string(), "E.types:5:22");
    let (annotation, entry_at) =
        parse_comment(" @talia: decreases\n    TRUE ", &Place::new("E.tla", 7, 3))
            .unwrap()
            .unwrap();
    assert_eq!(entry_at.to_string(), "E.tla:7:3");
    let Annotation::Decreases(text, at) = annotation else {
        panic!("a measure")
    };
    assert_eq!(text, "TRUE");
    assert_eq!(at.to_string(), "E.tla:8:5");
}
