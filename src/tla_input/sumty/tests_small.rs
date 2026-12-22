use super::tests::{conv, line, read, run};

#[test]
fn a_lone_value_of_two_sums_joins_both_enums_in_every_order() {
    let tla = "CONSTANTS Elevator, Person, N\nVARIABLES x, y\nInit == x = N /\\ y = N\nNext == x' = 1 /\\ y' = \"s\"";
    let cfg = "CONSTANTS\n  Elevator = {e1}\n  Person = {q1}\n  N = N\nINIT Init\nNEXT Next\n";
    let types = "type L = A(Int) | B(Elevator) by kind\ntype P = S(String) | Q(Person) by kind\nx: L\ny: P\n";
    let solved = run("TwoSums", tla, cfg, types).unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(solved.enums, vec!["Elevator = {e1, q1, N}".to_string()]);
    let line = line(tla, "Init ==");
    let n: Vec<&String> = solved
        .convs
        .iter()
        .filter(|(key, _)| key.contains(&format!(":{line}:")) && key.ends_with(" N"))
        .map(|(_, v)| v)
        .collect();
    assert_eq!(n, vec!["L.B(.)", "P.Q(.)"]);
    assert_eq!(
        conv(&solved, tla, "Next ==", "1").as_deref(),
        Some("L.A(.)")
    );
    assert_eq!(
        conv(&solved, tla, "Next ==", "\"s\"").as_deref(),
        Some("P.S(.)")
    );
}

#[test]
fn append_to_itself_is_not_a_value_that_contains_itself() {
    let tla = "EXTENDS Sequences\nVARIABLE q\nInit == q = <<>>\nNext == q' = Append(q, 1)";
    let solved =
        run("App", tla, "INIT Init\nNEXT Next\n", "").unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(solved.types["var q"], "List(Int)");
}

#[test]
fn a_set_that_holds_itself_is_refused() {
    let tla = "VARIABLE s\nInit == s = {}\nNext == s' = s \\cup {s}";
    let refusal = run("Occ", tla, "INIT Init\nNEXT Next\n", "").expect_err("s contains itself");
    let expected = format!(
        "Occ.tla:{}:14: a value that contains itself (typing class T2)",
        line(tla, "Next ==")
    );
    assert_eq!(refusal, expected);
}

#[test]
fn an_unprimed_guard_compares_and_widens_nothing() {
    let tla = "EXTENDS Integers\nCONSTANTS NoNum\nVARIABLES x, y\nInit == x = 0 /\\ y = NoNum\nNext == /\\ x = y\n        /\\ x' = x + 1\n        /\\ y' = x";
    let cfg = "CONSTANTS\n  NoNum = NoNum\nINIT Init\nNEXT Next\n";
    let types = "none NoNum\nx: Int\ny: Option(Int)\n";
    let solved = run("Guard", tla, cfg, types).unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(solved.types["var x"], "Int");
    assert_eq!(solved.types["var y"], "Option(Int) none NoNum");
    assert_eq!(
        conv(&solved, tla, "Next == /\\ x = y", "x").as_deref(),
        Some("Some(.)")
    );
    assert_eq!(
        conv(&solved, tla, "/\\ y' = x", "x").as_deref(),
        Some("Some(.)")
    );
    assert_eq!(
        conv(&solved, tla, "Init ==", "NoNum").as_deref(),
        Some("None")
    );
}

#[test]
fn an_empty_tuple_is_refused_as_the_none_of_a_list() {
    let tla = "EXTENDS Sequences\nVARIABLE q\nEmpty == <<>>\nInit == q = Empty\nNext == q' = q";
    let refusal = run(
        "EmptyNone",
        tla,
        "INIT Init\nNEXT Next\n",
        "none Empty\nq: Option(List(Int))\n",
    )
    .expect_err("the none condition");
    assert_eq!(
        refusal,
        "EmptyNone.types:2:4: none Empty: TLC does not compare its value FALSE with every value of the payload List(Int) (an equal value, or a stop), so None and Some(v) would not keep TLC's equality"
    );
}

#[test]
fn a_shared_field_whose_sets_stop_tlc_is_refused_at_the_declaration() {
    let tla = "VARIABLE r\nInit == r = [a |-> {1}, b |-> 0]\nNext == r' = r";
    let types = "type T = P(a: Set(Int), b: Int) | Q(a: Set(String), c: Int) by fields\nr: T\n";
    let refusal =
        run("RecLimit", tla, "INIT Init\nNEXT Next\n", types).expect_err("the record limit");
    assert_eq!(
        refusal,
        "RecLimit.types:1:6: the type declaration T: the constructors P and Q share the field a, and TLC stops when it compares its two types"
    );
}

#[test]
fn a_one_item_literal_takes_the_arity_of_its_slot() {
    let tla = "CONSTANTS Keys, NIL\nVARIABLE args\nInit == args = NIL\nNext == \\E key \\in Keys : args' = <<key>>";
    let cfg = "CONSTANTS\n  Keys = {k1, k2}\n  NIL = NIL\nINIT Init\nNEXT Next\n";
    let types = "type Args = One(k: Keys) | Two(k: Keys, v: Int) by position\nnone NIL\nargs: Option(Args)\n";
    let solved = run("Kv", tla, cfg, types).unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(
        conv(&solved, tla, "Next ==", "<<>>").as_deref(),
        Some("Some(Args.One(.))")
    );
    assert_eq!(
        conv(&solved, tla, "Init ==", "NIL").as_deref(),
        Some("None")
    );
}

#[test]
fn two_annotations_that_meet_by_equalities_are_refused_at_one_place() {
    let tla = "VARIABLES x, y\nKeep(p) == TRUE\nInit == TRUE\nNext == Keep(x') /\\ Keep(y')";
    let refusal = run(
        "UnionPlace",
        tla,
        "INIT Init\nNEXT Next\n",
        "x: String\ny: Int\n",
    )
    .expect_err("A01");
    let expected = format!(
        "UnionPlace.tla:{}:14: two annotated types meet in one value (A01)",
        line(tla, "Next ==")
    );
    assert_eq!(refusal, expected);
}

#[test]
fn a_key_with_two_expected_types_takes_their_join_in_every_order() {
    let tla = "CONSTANTS Proc, N, NoNum\nVARIABLES x, y, z, v, w\nInit == /\\ x = NoNum\n        /\\ y = NoNum\n        /\\ z = TRUE\nNext == \\/ x' = y\n        \\/ z' = x[N]\n        \\/ x' = w\n        \\/ w' = v\n        \\/ v' = [s \\in {N} |-> TRUE]";
    let cfg = "CONSTANTS\n  Proc = {p1}\n  N = N\n  NoNum = NoNum\nINIT Init\nNEXT Next\n";
    let types = "none NoNum\ny: Option(Map(Proc, Bool))\nz: Bool\n";
    let solved = run("TwoKeys", tla, cfg, types).unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(solved.types["var x"], "Option(Map(Proc, Bool)) none NoNum");
    assert_eq!(solved.enums, vec!["Proc = {p1, N}".to_string()]);
    assert_eq!(
        read(&solved, tla, "z' = x[N]", "x").as_deref(),
        Some("unwrap(.)")
    );
}

#[test]
fn a_fieldless_constructor_by_tag_is_the_record_of_its_tag() {
    let tla = "EXTENDS Naturals\nVARIABLE msg\nInit == msg = [type |-> \"1a\", bal |-> 0]\nNext == \\/ /\\ msg.type = \"1a\"\n           /\\ msg' = [type |-> \"1b\", bal |-> msg.bal, val |-> msg.bal + 1]\n        \\/ /\\ msg.val = 3\n           /\\ msg' = [type |-> \"end\"]";
    let types = "type Msg = Prepare(bal: Int) as \"1a\" | Promise(bal: Int, val: Int) as \"1b\" | Done as \"end\" by tag type\nmsg: Msg\n";
    let solved = run("TagEnd", tla, "INIT Init\nNEXT Next\n", types)
        .unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(
        conv(&solved, tla, "Init ==", "record").as_deref(),
        Some("Msg.Prepare(.)")
    );
    assert_eq!(
        conv(&solved, tla, "msg' = [type |-> \"1b\"", "record").as_deref(),
        Some("Msg.Promise(.)")
    );
    assert_eq!(
        conv(&solved, tla, "msg' = [type |-> \"end\"]", "record").as_deref(),
        Some("Msg.Done(.)")
    );
    assert_eq!(
        read(&solved, tla, "/\\ msg.val = 3", "msg").as_deref(),
        Some("field val of Msg, missing")
    );
}

#[test]
fn an_inline_cast_converts_its_node() {
    let tla = "EXTENDS Integers\nCONSTANT Node\nVARIABLE v\nInit == v = (* @talia: Location *) 0\nNext == v' = (* @talia: Location *) (IF v = 0 THEN 1 ELSE CHOOSE n \\in Node : TRUE)";
    let cfg = "CONSTANT Node = {n1}\nINIT Init\nNEXT Next\n";
    let types = "type Location = Floor(Int) | Car(Node) by kind\n";
    let solved = run("Cast", tla, cfg, types).unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(solved.types["var v"], "Location");
    assert_eq!(
        conv(&solved, tla, "Init ==", "0").as_deref(),
        Some("Location.Floor(.)")
    );
    assert_eq!(
        conv(&solved, tla, "Next ==", "1").as_deref(),
        Some("Location.Floor(.)")
    );
    assert_eq!(
        conv(&solved, tla, "Next ==", "CHOOSE").as_deref(),
        Some("Location.Car(.)")
    );
    assert_eq!(
        conv(&solved, tla, "Next ==", "IF"),
        None,
        "the IF is a value of the cast type"
    );
}

#[test]
fn an_infinite_set_is_never_imaged() {
    let tla = "EXTENDS Integers\nCONSTANT Car\nVARIABLE loc\nInit == loc = 1\nNext == \\/ loc' = 1\n        \\/ \\E c \\in Car : loc' = c\nInNat == loc \\in Nat";
    let cfg = "CONSTANT Car = {c1}\nINIT Init\nNEXT Next\nINVARIANT InNat\n";
    let types = "type Loc = AtFloor(Int) | InCar(Car) by kind\nloc: Loc\n";
    let refusal = run("InNat", tla, cfg, types).expect_err("Nat is not imaged");
    let expected = format!(
        "InNat.tla:{}:18: an infinite set (Nat, Int, STRING) meets a set of a declared sum or Option: it is never imaged",
        line(tla, "InNat ==")
    );
    assert_eq!(refusal, expected);
}

#[test]
fn only_a_model_that_declares_a_sum_takes_the_solver_path() {
    use super::super::emit::emit;
    use super::plan::PLANS;
    let count = || PLANS.with(|count| count.get());
    let tla = "EXTENDS Sequences\nVARIABLE q\nInit == q = <<>>\nNext == q' = Append(q, 1)";
    let (_folder, model) = super::tests::load_model("NoSum", tla, "INIT Init\nNEXT Next\n", "");
    assert!(!super::declares_sum(&model));
    let before = count();
    let _ = emit(&model);
    assert_eq!(
        count(),
        before,
        "a model with no declared sum entered the solver path"
    );
    let opt = "none NoNum\nx: Option(Int)\n";
    let tla = "CONSTANTS NoNum\nVARIABLE x\nInit == x = NoNum\nNext == x' = 1";
    let cfg = "CONSTANTS\n  NoNum = NoNum\nINIT Init\nNEXT Next\n";
    let (_folder, model) = super::tests::load_model("OptOnly", tla, cfg, opt);
    assert!(
        !super::declares_sum(&model),
        "an Option alone is not a declared sum"
    );
    let _ = emit(&model);
    assert_eq!(
        count(),
        before,
        "an Option-only model entered the solver path"
    );
    let types = "type L = A(Int) | B(Elevator) by kind\nx: L\n";
    let tla = "CONSTANTS Elevator\nVARIABLE x\nInit == x = 1\nNext == \\E e \\in Elevator : x' = e";
    let cfg = "CONSTANTS\n  Elevator = {e1}\nINIT Init\nNEXT Next\n";
    let (_folder, model) = super::tests::load_model("WithSum", tla, cfg, types);
    assert!(super::declares_sum(&model));
    let _ = emit(&model);
    assert_eq!(count(), before + 1);
}

#[test]
fn a_field_of_two_types_in_two_constructors_is_a_read_of_its_own_type() {
    let tla = "CONSTANT Val\nVARIABLES m, x\nInit == m = [type |-> \"p\", a |-> 1, b |-> 2] /\\ x = 0\nNext == x' = m.a /\\ m' = m";
    let cfg = "CONSTANT Val = {v1}\nINIT Init\nNEXT Next\n";
    let types = "type M = P(a: Int, b: Int) as \"p\" | Q(a: Val) as \"q\" by tag type\ntype IV = I(Int) | V(Val) by kind\nm: M\nx: IV\n";
    let solved = run("FieldTwo", tla, cfg, types).unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(
        read(&solved, tla, "Next ==", "m").as_deref(),
        Some("field a of M")
    );
    assert_eq!(
        conv(&solved, tla, "Next ==", ".a"),
        None,
        "m.a is a value of IV"
    );
    let untyped = "CONSTANT Val\nVARIABLES m, y\nInit == m = [type |-> \"p\", a |-> 1, b |-> 2] /\\ y = 0\nNext == y' = m.a /\\ m' = m";
    let types = "type M = P(a: Int, b: Int) as \"p\" | Q(a: Val) as \"q\" by tag type\nm: M\n";
    let refusal = run("FieldTwoBare", untyped, cfg, types).expect_err("no declared sum holds both");
    assert!(
        refusal.contains("one value has two kinds: an integer and a model value"),
        "{refusal}"
    );
}

#[test]
fn two_constructors_by_tag_of_one_field_set_are_refused_at_the_declaration() {
    let tla =
        "VARIABLE m\nInit == m = [type |-> \"p\", a |-> 1]\nNext == m' = [type |-> \"q\", a |-> 2]";
    let types = "type M = P(a: Int) as \"p\" | Q(a: Int) as \"q\" by tag type\nm: M\n";
    let refusal = run("TagSame", tla, "INIT Init\nNEXT Next\n", types)
        .expect_err("the by-tag declaration limit");
    assert!(
        refusal.contains("tells them apart by their field sets only"),
        "{refusal}"
    );
}
