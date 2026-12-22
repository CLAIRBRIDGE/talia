use super::*;
use talia::tla_input::intern::{self, Order};

const Q1: &[&str] = &["q1s2", "q1s1"];
const Q2: &[&str] = &["q2zid", "q2yid"];
const Q3: &[&str] = &["q3zfl", "q3yfl"];
const Q4: &[&str] = &["q4yc", "q4zc"];
const Q5: &[&str] = &["q5zu", "q5yu"];
const Q6: &[&str] = &["6060", "q6y"];
const Q7: &[&str] = &[
    "q7k",
    "ENABLED",
    "UNCHANGED",
    "SUBSET",
    "UNION",
    "DOMAIN",
    "STRING",
    "FALSE",
    "TRUE",
    "BOOLEAN",
    "EXTENDS",
    "TLC",
    "Sequences",
    "CONSTANT",
    "==",
    "RECURSIVE",
    "IF",
    "THEN",
    "ELSE",
    "LET",
    "CHOOSE",
    "IN",
    "ASSUME",
    "Nat",
    "Len",
    "Seq",
    "CASE",
    "q7z",
    "OTHER",
    "EXCEPT",
    "MODULE",
];
const Q8: &[&str] = &["q8zb", "q8y"];
const Q9: &[&str] = &["q9zd", "q9y"];
const S2_STRINGS: &[&str] = &["Len", "nc", "ne", "na", "nd", "nb", "nl", "ni", "nr", "zst"];
const S2_IDENTIFIERS: &[&str] = &["nidr", "nidc"];
const S3_ALL: &[&str] = &[
    "lead",
    "'",
    "-",
    "+",
    "=",
    "/\\",
    "\\/",
    "ENABLED",
    "UNCHANGED",
    "SUBSET",
    "UNION",
    "DOMAIN",
    "#",
    "\\in",
    "\\cup",
    "..",
    "STRING",
    "FALSE",
    "TRUE",
    "BOOLEAN",
    "IonS3",
    "EXTENDS",
    "CONSTANT",
    "K",
    "VARIABLE",
    "x3",
    "==",
    "INSTANCE",
    "Zinit",
    "Znext",
    "Zinv",
    "RECURSIVE",
    "IF",
    "THEN",
    "<<",
    ">>",
    "ELSE",
    "LET",
    "CHOOSE",
    "IN",
    "ASSUME",
    "LOCAL",
    "Nat",
    "|->",
    "CASE",
    "SF_",
    "WF_",
    "LAMBDA",
    "lead2",
    "6060",
    "ACTION",
    "ASSUMPTION",
    "AXIOM",
    "BY",
    "CONSTANTS",
    "COROLLARY",
    "DEF",
    "DEFINE",
    "DEFS",
    "EXCEPT",
    "HAVE",
    "HIDE",
    "LEMMA",
    "MODULE",
    "NEW",
    "OBVIOUS",
    "OMITTED",
    "ONLY",
    "OTHER",
    "PICK",
    "PROOF",
    "PROPOSITION",
    "PROVE",
    "QED",
    "STATE",
    "SUFFICES",
    "TAKE",
    "TEMPORAL",
    "THEOREM",
    "USE",
    "VARIABLES",
    "WITH",
    "WITNESS",
    "Int",
    "Real",
    "Infinity",
    "INIT",
    "NEXT",
    "INVARIANT",
];
const S4_WORDS: &[&str] = &[
    "lead",
    "IonS4",
    "EXTENDS",
    "S",
    "x",
    "y",
    "out",
    "val",
    "v",
    "n",
    "i",
    "d",
    "e",
    "f",
    "g",
    "w",
    "s",
    "Op",
    "p",
    "j",
    "a",
    "b",
    "t",
    "m",
    "Test",
    "F",
    "seq",
    "T",
    "lead2",
    "foo",
    "level",
    "diameter",
    "distinct",
    "duration",
    "queue",
    "generated",
    "config",
    "spec",
    "action",
    "stats",
    "mode",
    "bfs",
    "depth",
    "seed",
    "fingerprint",
    "worker",
    "exit",
    "pause",
    "Token",
    "UnnamedAction",
    "init",
    "Init",
    "Next",
    "next",
    "name",
    "value",
    "result",
    "error",
    "state",
    "states",
    "trace",
    "behavior",
    "done",
    "start",
    "idle",
    "ready",
    "left",
    "right",
    "up",
    "down",
    "c",
    "z",
    "msg",
    "type",
    "tok",
    "black",
    "white",
    "red",
    "green",
    "phase",
    "id",
    "r",
    "q",
    "k",
    "N",
    "M",
    "P",
    "R",
    "self",
    "pc",
    "Done",
    "stack",
    "procedure",
    "vars",
    "Spec",
    "Termination",
    "TypeOK",
    "Inv",
    "Nodes",
    "Node",
    "Proc",
    "Procs",
    "Values",
    "Value",
    "None",
    "Nil",
    "null",
    "nil",
    "true",
    "false",
];

fn order(spec: &str, cfg: &str) -> Order {
    let tla = fixture(&format!("{spec}.tla"));
    intern::of_files_with(&tla, &fixture(cfg), None)
        .unwrap_or_else(|refusal| panic!("{spec}: {}", refusal.message))
}

fn assert_tlc_order(order: &Order, tlc: &[&str]) {
    let place = |name: &&str| {
        order
            .names()
            .iter()
            .position(|known| known == name)
            .unwrap_or_else(|| panic!("{name} is not met"))
    };
    let mut ours: Vec<&str> = tlc.iter().rev().copied().collect();
    ours.sort_by_key(place);
    assert_eq!(ours, tlc);
}

#[test]
fn the_names_of_the_root_module_follow_tlc() {
    let order = order("IonS1", "IonS1.cfg");
    for tlc in [Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9] {
        assert_tlc_order(&order, tlc);
    }
    assert_eq!(
        order.parsed,
        ["IonS1", "TLC", "Sequences", "Naturals", "FiniteSets"]
    );
    assert_eq!(
        order.semantic,
        ["Naturals", "Sequences", "FiniteSets", "TLC", "IonS1"]
    );
}

#[test]
fn modules_are_read_in_tlcs_order_and_strings_come_after_identifiers() {
    let order = order("IonS2", "IonS2.cfg");
    assert_tlc_order(&order, S2_STRINGS);
    assert_tlc_order(&order, S2_IDENTIFIERS);
    assert_eq!(
        order.parsed,
        [
            "IonS2",
            "IonS2A",
            "IonS2B",
            "Sequences",
            "IonS2L",
            "TLC",
            "IonS2C",
            "IonS2D",
            "IonS2I",
            "IonS2E",
            "Naturals",
            "FiniteSets"
        ]
    );
    assert_eq!(
        order.semantic,
        [
            "IonS2C",
            "IonS2E",
            "IonS2A",
            "IonS2D",
            "IonS2B",
            "Naturals",
            "Sequences",
            "IonS2L",
            "FiniteSets",
            "TLC",
            "IonS2I",
            "IonS2"
        ]
    );
}

#[test]
fn the_cfg_values_come_before_the_names_that_sany_knows_at_start() {
    let order = order("IonS3", "IonS3.cfg");
    assert_tlc_order(&order, S3_ALL);
    assert_eq!(
        order.parsed,
        [
            "IonS3",
            "IonS3A",
            "TLC",
            "Sequences",
            "IonS3I",
            "IonS3X",
            "IonS3E",
            "Naturals",
            "FiniteSets"
        ]
    );
    assert_eq!(
        order.semantic,
        [
            "IonS3E",
            "IonS3A",
            "Naturals",
            "Sequences",
            "FiniteSets",
            "TLC",
            "IonS3X",
            "IonS3I",
            "IonS3"
        ]
    );
    assert_eq!(order.rank("lead"), Ok(0));
    assert!(order.rank("Zinit").is_ok());
    for unplaced in ["SF_", "WF_", "LAMBDA", "\\in", "6060", "made at run time"] {
        assert!(order.rank(unplaced).is_err(), "{unplaced}");
    }
}

#[test]
fn no_common_word_is_known_before_the_root_module() {
    assert_tlc_order(&order("IonS4", "IonS4.cfg"), S4_WORDS);
}

#[test]
fn record_fields_and_cfg_model_values_follow_tlc() {
    assert_tlc_order(
        &order("IonR1", "IonR1.cfg"),
        &["fa", "fb", "fc", "v2", "v1"],
    );
    assert_tlc_order(
        &order("IonR2", "IonR2.cfg"),
        &["fb", "fa", "fc", "v2", "v1"],
    );
    assert_tlc_order(
        &order("IonC", "IonC.cfg"),
        &["mb", "ma", "cs2", "cs1", "cs3"],
    );
}
