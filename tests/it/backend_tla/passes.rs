use talia::{backend, check, parser};

fn emit(body: &str) -> String {
    let checked = check::check(parser::parse("passes.tal", body).unwrap()).unwrap();
    backend::compile(&checked, "Model")
        .unwrap()
        .artifacts
        .source
}

const TYPES: &str = "
type Node {
  N1
  N2
}
type Kind {
  K1
  K2
}
type Vote {
  Vote(bal: Int, who: Node)
}
type Message {
  Ask(src: Node, bal: Int)
  Reply(src: Node, bal: Int, votes: Map(Int, Vote))
  Done(upto: Int)
}
type Row {
  Row(kind: Kind, votes: Map(Int, Vote), leader: Node?)
}
";

fn model(extra: &str, invariant: &str) -> String {
    let mut text = TYPES.to_string();
    text.push_str(&format!(
        "
param nodes: Set(Node)
derived ballots = 1..2
derived slots = 1..nodes.size
state msgs: Set(Message)
state rows[nodes]: Row
state count: Int
{extra}
init {{
  msgs = {{}}
  rows = {{n in nodes |-> Row(kind: K1, votes: {{s in slots |-> Vote(bal: 0, who: N1)}}, leader: None)}}
  count = 0
}}
action tick {{
  next {{ count' = count }}
}}
step {{ choose {{ tick }} }}
invariant check_it {{ {invariant} }}
scenario small {{ nodes = {{N1, N2}} }}
spec main {{ run small }}
"
    ));
    text
}

const MESSAGE_OK: &str = "
fn message_ok(m: Message) -> Bool {
  case m {
    Ask(src, bal) -> src in nodes && bal in ballots
    Reply(src, bal, votes) ->
      src in nodes && bal in ballots && map.keys(votes) == slots &&
        all s in slots { votes[s].bal in {0} union ballots && votes[s].who in nodes }
    Done(upto) -> upto in slots
  }
}
";

#[test]
fn a_type_check_through_a_call_becomes_a_subset_of_a_lazy_set() {
    let output = emit(&model(MESSAGE_OK, "all m in msgs { message_ok(m) }"));
    assert!(
        output.contains("v_msgs \\subseteq TaliaConstant_"),
        "{output}"
    );
    assert!(output.contains("[tag: {\"Ask\"}, "), "{output}");
    assert!(output.contains("[def_slots -> [bal: "), "{output}");
    assert!(!output.contains("\\A "), "{output}");
}

#[test]
fn a_field_with_no_test_uses_its_type() {
    let output = emit(&model(
        "",
        "all n in nodes { (rows[n].leader == None || rows[n].leader.value in nodes)
           && map.keys(rows[n].votes) == slots
           && all s in slots { rows[n].votes[s].bal in {0} union ballots && rows[n].votes[s].who in nodes } }",
    ));
    assert!(output.contains("v_rows \\in TaliaConstant_"), "{output}");
    assert!(output.contains("kind: {Kind_K1, Kind_K2}"), "{output}");
    assert!(output.contains("[tag: {\"Option"), "{output}");
}

#[test]
fn an_arm_with_a_relation_keeps_the_case() {
    let output = emit(&model(
        "
fn message_ok(m: Message) -> Bool {
  case m {
    Ask(src, bal) -> src in nodes && bal > 0
    Reply(src, bal, votes) -> src in nodes
    Done(upto) -> upto in slots
  }
}
",
        "all m in msgs { message_ok(m) }",
    ));
    assert!(output.contains("\\A "), "{output}");
    assert!(output.contains("CASE "), "{output}");
    assert!(!output.contains("\\subseteq"), "{output}");
}

#[test]
fn a_field_before_tag_with_two_types_keeps_the_case() {
    let output = emit(
        "
type Two {
  A(a: Int)
  B(a: Bool)
}
state t: Two
init { t = A(a: 1) }
action tick { next { t' = t } }
step { choose { tick } }
fn ok(v: Two) -> Bool {
  case v {
    A(a) -> a in 1..2
    B(a) -> a in {True}
  }
}
invariant check_it { ok(t) }
spec main {}
",
    );
    assert!(output.contains("CASE "), "{output}");
}

#[test]
fn a_set_that_can_fail_is_not_moved() {
    let output = emit(&model(
        "derived bad = {pick {k in 1..2 | k == 3}}",
        "all m in msgs { all k in bad { k in bad } }",
    ));
    assert!(output.contains("\\A "), "{output}");
}

#[test]
fn a_lookup_with_no_proof_keeps_its_check() {
    let output = emit(&model(
        "fn ok(v: Map(Int, Int)) -> Bool { all s in slots { v[s] in ballots } }",
        "count == 0",
    ));
    assert!(output.contains("map lookup key is absent"), "{output}");
}

#[test]
fn a_conjunct_with_no_test_form_keeps_its_place() {
    let output = emit(&model(
        "",
        "count > 0 && all m in msgs { m in {Done(upto: 1)} }",
    ));
    let guard = output.find("v_count > 0").unwrap_or(0);
    let test = output.find("v_msgs \\subseteq").unwrap_or(0);
    assert!(guard < test, "{output}");
}

#[test]
fn a_closed_value_has_one_definition_and_a_state_read_has_none() {
    let output = emit(&model(
        "",
        "all n in nodes { count in ({0} union (1..nodes.size)) } && count + nodes.size >= 0",
    ));
    assert!(output.contains("\nTaliaConstant_0 =="), "{output}");
    assert!(!output.contains("TaliaConstant_0 == (v_count"), "{output}");
}

#[test]
fn list_lex_leq_needs_no_recursion() {
    let output = emit(
        "
state a: List(Int)
init { a = [1, 2] }
action tick { next { a' = a } }
step { choose { tick } }
invariant p { list.lex_leq(a, [1, 3]) }
spec main {}
",
    );
    assert!(!output.contains("RECURSIVE"), "{output}");
    assert!(output.contains("CHOOSE "), "{output}");
}

#[test]
fn a_call_with_only_state_arguments_becomes_its_body() {
    let output = emit(
        "
state a: Int
state b: Int
fn sum(x: Int, y: Int) -> Int { x + y }
fn other(x: Int, y: Int) -> Int { x - y }
init {
  a = 0
  b = 0
}
action tick {
  next {
    a' = a
    b' = b
  }
}
step { choose { tick } }
invariant p { sum(a, b) >= other(a + 1, b) }
spec main {}
",
    );
    assert!(!output.contains("def_sum(v_a"), "{output}");
    assert!(output.contains("def_other(("), "{output}");
}

const ITEMS: &str = "
type Message {
  Item(value: Int, keep: Bool)
  Other(value: Int)
}
state msgs: Set(Message)
init { msgs = {} }
action tick { next { msgs' = msgs } }
step { choose { tick } }
";

#[test]
fn a_filter_on_a_tag_gives_its_elements_the_tag() {
    let output = emit(&format!(
        "{ITEMS}invariant p {{ {{Item(value, keep) in msgs | keep && value > 0}}.size >= 0 }}\nspec main {{}}\n"
    ));
    assert!(!output.contains("CASE "), "{output}");
    let spaced = output.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(spaced.contains(".tag = \"Item\")"), "{output}");
    assert!(spaced.contains(".keep /\\"), "{output}");
}

#[test]
fn a_case_with_no_known_tag_stays() {
    let output = emit(&format!(
        "{ITEMS}invariant p {{ all m in msgs {{ case m {{\n  Item(value, keep) -> keep\n  Other(value) -> value > 0\n}} }} }}\nspec main {{}}\n"
    ));
    assert!(output.contains("CASE "), "{output}");
}

const FLAGS: &str =
    "const nodes = 0..2\nstate flags[nodes]: Bool\ninit { flags = {i in nodes |-> False} }\n";

#[test]
fn a_dominated_check_goes_and_the_first_check_stays() {
    let output = emit(&format!(
        "{FLAGS}step {{ next {{ flags'[9] = !flags[9] }} }}\nspec main {{}}\n"
    ));
    assert!(
        output.contains("indexed update is outside the fixed domain"),
        "{output}"
    );
    assert!(!output.contains("map lookup key is absent"), "{output}");
    assert!(output.contains(" EXCEPT ![9]"), "{output}");
}

#[test]
fn a_disjunction_gives_no_fact_to_the_next_disjunct() {
    let output = emit(&format!(
        "{FLAGS}step {{ choose {{\n  next {{ flags'[9] = !flags[9] }}\n  next {{ flags'[9] = flags[9] }}\n}} }}\nspec main {{}}\n"
    ));
    assert_eq!(
        output
            .matches("indexed update is outside the fixed domain")
            .count(),
        2,
        "{output}"
    );
}

const LOCALS: &str = "
const procs = 1..3
type Local {
  Local(n: 0..3, m: Int)
}
state num[procs]: 0..3
init { num = {p in procs |-> 0} }
fn ok(s: Map(Int, Local)) -> Bool { all i in procs { s[i].n >= 0 } }
";

#[test]
fn a_value_in_its_range_has_no_check() {
    let output = emit(&format!(
        "{LOCALS}step {{ choose p in procs {{ next {{ num'[p] = 3 - 3 }} }} }}\ninvariant p {{ ok({{p in procs |-> Local(n: num[p], m: 0)}}) }}\nspec main {{}}\n"
    ));
    let invariant = output.split("def_p ==").nth(1).unwrap_or("");
    assert!(!invariant.contains("declared range"), "{output}");
    assert!(!invariant.contains(" = local_generated_"), "{output}");
    let step = output.split("Next ==").nth(1).unwrap_or("");
    assert!(!step.contains("declared range"), "{output}");
    let type_ok = output.split("TaliaTypeOK ==").nth(1).unwrap_or("");
    assert!(type_ok.trim_start().starts_with("TRUE"), "{output}");
    let init = output.split("Init ==").nth(1).unwrap_or("");
    assert!(
        init.contains("num is outside its declared range"),
        "{output}"
    );
}

#[test]
fn a_value_that_can_leave_its_range_keeps_its_check() {
    let output = emit(&format!(
        "{LOCALS}step {{ choose p in procs {{ next {{ num'[p] = num[p] + 1 }} }} }}\ninvariant p {{ ok({{p in procs |-> Local(n: num[p] + 1, m: 0)}}) }}\nspec main {{}}\n"
    ));
    let invariant = output.split("def_p ==").nth(1).unwrap_or("");
    assert!(
        invariant.contains("n is outside its declared range"),
        "{output}"
    );
    let step = output.split("Next ==").nth(1).unwrap_or("");
    assert!(
        step.contains("num is outside its declared range"),
        "{output}"
    );
    assert!(!step.contains("(DOMAIN v_num')"), "{output}");
}

#[test]
fn a_value_below_a_binder_that_does_not_read_it_moves_above_the_binder() {
    let source = format!(
        "{FLAGS}state level: Int\ninit {{ level = 0 }}\nstep {{ next {{ level' = level }} }}\ninvariant p {{ all i in nodes {{ all j in nodes {{ flags[i] == (level + i > 0) || j >= 0 }} }} }}\nspec main {{}}\n"
    )
    .replace("init { flags = {i in nodes |-> False} }\n", "")
    .replace(
        "init { level = 0 }",
        "init {\n  flags = {i in nodes |-> False}\n  level = 0\n}",
    );
    let checked = check::check(parser::parse("passes.tal", &source).unwrap()).unwrap();
    let shared = backend::compile(&checked, "Model")
        .unwrap()
        .artifacts
        .source;
    let invariant = shared.split("def_p ==").nth(1).unwrap_or("");
    let inner = invariant.rfind("\\A ").unwrap();
    let outer = invariant.find("\\A ").unwrap();
    let held = invariant[outer..inner].find("LET local_generated_");
    assert!(held.is_some(), "{shared}");
    let options = backend::CompileOptions {
        tla_passes: backend::TlaPasses {
            let_share: false,
            ..Default::default()
        },
        ..Default::default()
    };
    let plain = backend::compile_with_options(&checked, "Model", options)
        .unwrap()
        .artifacts
        .source;
    let invariant = plain.split("def_p ==").nth(1).unwrap_or("");
    assert!(!invariant.contains("LET "), "{plain}");
}

#[test]
fn a_test_by_not_equal_joins_the_set() {
    let output = emit(
        "
type Value {
  V1
  V2
  Nothing
}
type Note {
  Put(v: Value, b: Int)
  Drop(b: Int)
}
state notes: Set(Note)
init { notes = {} }
action tick { next { notes' = notes } }
step { choose { tick } }
invariant p { all m in notes { case m {
  Put(v, b) -> v != Nothing && b in 0..2
  Drop(b) -> b in 0..2
} } }
spec main {}
",
    );
    assert!(output.contains("v_notes \\subseteq"), "{output}");
    assert!(output.contains(" \\ {Value_Nothing}"), "{output}");
}

#[test]
fn a_definition_that_only_passes_on_is_skipped() {
    let output = emit(&model(
        "fn positive(x: Int) -> Bool { x > 0 }\nfn above(x: Int) -> Bool { positive(x) }",
        "above(count + 1) || count == 0",
    ));
    let invariant = output.split("def_check_it ==").nth(1).unwrap_or("");
    assert!(invariant.contains("def_positive("), "{output}");
    assert!(!invariant.contains("def_above("), "{output}");
}

#[test]
fn a_call_with_a_return_range_keeps_its_check() {
    let output = emit(
        "fn bump(ballot: Int) -> 0..1 { ballot + 2 }
state value: Int
init { value = 0 }
step { next { value' = if value == 0 { bump(value) } else { bump(0) } } }
spec main {}
",
    );
    let calls = output
        .lines()
        .filter(|line| !line.starts_with("def_bump("))
        .map(|line| line.matches("def_bump(").count())
        .sum::<usize>();
    assert_eq!(calls, 2, "{output}");
    assert!(output.contains("def_bump(v_value)"), "{output}");
    assert!(output.contains("def_bump(0)"), "{output}");
}
