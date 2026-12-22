use crate::support;

use std::time::Duration;
use talia::{backend, check, parser, trace};

fn compile(body: &str) -> backend::Compilation {
    let checked = check::check(parser::parse("fixed-keys.tal", body).unwrap()).unwrap();
    backend::compile(&checked, "Model").unwrap()
}

fn model(domain: &str, key: &str, extra: &str) -> String {
    let mut inputs = Vec::new();
    if extra.contains("param n:") {
        inputs.push("n = 3");
    }
    if extra.contains("param other:") {
        inputs.push("other = {9}");
    }
    if extra.contains("param arbitrary:") {
        inputs.push("arbitrary = 9");
    }
    let spec = if inputs.is_empty() {
        "spec main {}".into()
    } else {
        format!(
            "scenario inputs {{ {} }}\nspec main {{ run inputs }}",
            inputs.join("\n")
        )
    };
    format!(
        "const nodes = 0..2\nstate flags[nodes]: Bool\n{extra}\ninit {{ flags = {{i in nodes |-> False}} }}\nstep {{ choose key in {domain} {{ next {{ flags'[{key}] = !flags[{key}] }} }} }}\n{spec}\n"
    )
}

fn assert_direct(source: &str) {
    let compiled = compile(source);
    let output = &compiled.artifacts.source;
    assert!(!output.contains("map lookup key is absent"), "{output}");
    assert!(
        !output.contains("indexed update is outside the fixed domain"),
        "{output}"
    );
    assert!(output.contains(" EXCEPT !["), "{output}");
}

fn assert_checked(source: &str) {
    let compiled = compile(source);
    let output = &compiled.artifacts.source;
    assert!(
        output.contains("indexed update is outside the fixed domain"),
        "{output}"
    );
}

#[test]
fn fixed_keys_binders_and_subsets_emit_plain_reads_and_except() {
    for domain in [
        "nodes",
        "nodes - {0}",
        "{i in nodes | i > 0}",
        "selected",
        "rng(0, 1)",
    ] {
        let extra = "const selected = {i in nodes | i > 0}\nfn rng(low: Int, high: Int) -> Set(Int) { {i in nodes | low <= i && i <= high} }";
        assert_direct(&model(domain, "key", extra));
    }
}

#[test]
fn fixed_keys_all_action_arguments_must_be_proved() {
    let base = "const nodes = 0..2\nstate flags[nodes]: Bool\ninit { flags = {i in nodes |-> False} }\naction flip(key: Int) { next { flags'[key] = !flags[key] } }\n";
    assert_direct(&format!(
        "{base}step {{ choose key in nodes - {{0}} {{ flip(key) }} }}\nspec main {{}}\n"
    ));
    assert_checked(&format!(
        "{base}step {{ choose {{ choose key in nodes {{ flip(key) }}\nflip(9) }} }}\nspec main {{}}\n"
    ));
}

#[test]
fn fixed_keys_arbitrary_and_unrelated_keys_keep_assertions() {
    for (domain, key, extra) in [
        ("nodes", "9", ""),
        ("other", "key", "param other: Set(Int)"),
        ("nodes", "arbitrary", "param arbitrary: Int"),
    ] {
        assert_checked(&model(domain, key, extra));
    }
}

#[test]
fn fixed_keys_nonfixed_maps_keep_assertions_and_override() {
    let source = model("nodes", "key", "").replace("flags[nodes]: Bool", "flags: Map(Int, Bool)");
    let output = compile(&source).artifacts.source;
    assert!(output.contains("map lookup key is absent"), "{output}");
    assert!(output.contains(" @@"), "{output}");
    assert!(!output.contains(" EXCEPT !["), "{output}");
}

#[test]
fn fixed_keys_literal_bounds_require_a_checked_assumption() {
    let base = model("nodes", "0", "param n: Int").replace("0..2", "0..(n - 1)");
    assert_checked(&base);
    assert_direct(&format!("{base}assume positive {{ n >= 1 }}\n"));
    assert_checked(&format!(
        "{}assume positive {{ n >= 1 }}\n",
        base.replace("flags'[0]", "flags'[3]")
            .replace("!flags[0]", "!flags[3]")
    ));
    assert_checked(&format!("{base}assume optional {{ n >= 1 || n == 0 }}\n"));
}

#[test]
fn fixed_keys_overlap_checks_are_kept() {
    let source = "const nodes = 0..2\nstate flags[nodes]: Bool\ninit { flags = {i in nodes |-> False} }\nstep { choose i in nodes { choose j in nodes { next { flags'[i] = True\nflags'[j] = False } } } }\nspec main {}\n";
    let output = compile(source).artifacts.source;
    assert!(
        output.contains("indexed update targets overlap"),
        "{output}"
    );
    assert!(
        !output.contains("indexed update is outside the fixed domain"),
        "{output}"
    );
}

fn apalache_text(source: &str, inductive: bool) -> String {
    let checked = check::check(parser::parse("fixed-keys.tal", source).unwrap()).unwrap();
    let build = if inductive {
        backend::compile_apalache_inductive(&checked, "Model")
    } else {
        backend::compile_apalache(&checked, "Model", Some(1))
    };
    build.unwrap().artifacts.source
}

#[test]
fn fixed_keys_apalache_uses_the_proof_outside_the_inductive_check() {
    let proved = apalache_text(&model("nodes", "key", ""), false);
    assert!(!proved.contains("map lookup key is absent"), "{proved}");
    assert!(
        !proved.contains("indexed update is outside the fixed domain"),
        "{proved}"
    );
    assert!(proved.contains(" EXCEPT !["), "{proved}");
    for output in [
        apalache_text(&model("0..3", "key", ""), false),
        apalache_text(&model("nodes", "key", ""), true),
    ] {
        assert!(output.contains("map lookup key is absent"), "{output}");
        assert!(
            output.contains("indexed update is outside the fixed domain"),
            "{output}"
        );
    }
}

#[test]
fn fixed_keys_output_golden() {
    let path = "tests/fixtures/fixed-keys.tal";
    let checked =
        check::check(parser::parse(path, &std::fs::read_to_string(path).unwrap()).unwrap())
            .unwrap();
    let output = backend::compile(&checked, "Model")
        .unwrap()
        .artifacts
        .source;
    let golden = "tests/golden/fixed-keys.tla";
    if std::env::var_os("TALIA_UPDATE_FIXED_KEYS_GOLDEN").is_some() {
        std::fs::write(golden, &output).unwrap();
    }
    assert_eq!(output, std::fs::read_to_string(golden).unwrap());
}

#[test]
fn fixed_keys_guarded_updates_keep_the_guard() {
    let source = model("nodes", "key", "").replace(
        "flags'[key] = !flags[key]",
        "if key > 0 { flags'[key] = !flags[key] }",
    );
    let output = compile(&source).artifacts.source;
    assert!(!output.contains("map lookup key is absent"), "{output}");
    assert!(
        !output.contains("indexed update is outside the fixed domain"),
        "{output}"
    );
    assert!(output.contains(" EXCEPT !["), "{output}");
    assert!(output.contains("ELSE v_flags"), "{output}");
}

fn nested_model(row_domain: &str, inner: &str, extra: &str) -> String {
    format!(
        "const nodes = 1..3\nstate grid[nodes]: Map(Int, Int)\ninit {{ grid = {{p in nodes |-> {{q in {row_domain} |-> 0}}}} }}\naction mark(p: Int, q: Int) {{ next {{ grid'[p][{inner}] = 1 }} }}\nstep {{ choose {{ choose p in nodes {{ choose q in nodes {{ mark(p, q) }} }}\n{extra}next {{}} }} }}\nspec main {{}}\n"
    )
}

fn assert_nested_direct(source: &str) {
    let output = compile(source).artifacts.source;
    assert!(!output.contains("map lookup key is absent"), "{output}");
    assert!(!output.contains("(DOMAIN (v_grid)["), "{output}");
    assert!(!output.contains(" @@"), "{output}");
    assert!(output.contains("[v_grid EXCEPT !["), "{output}");
}

fn assert_nested_tested(source: &str) {
    let output = compile(source).artifacts.source;
    assert!(output.contains("map lookup key is absent"), "{output}");
    assert!(output.contains("(DOMAIN (v_grid)["), "{output}");
    assert!(output.contains(" @@"), "{output}");
}

#[test]
fn nested_write_is_plain_except_when_init_and_every_write_keep_the_row_domain() {
    assert_nested_direct(&nested_model("nodes", "q", ""));
    assert_nested_direct(&nested_model(
        "nodes",
        "q",
        "choose p in nodes { next { grid'[p] = {r in nodes |-> 2} } }\n",
    ));
    let guarded =
        nested_model("nodes", "q", "").replace("grid'[p][q] = 1", "if q > 1 { grid'[p][q] = 1 }");
    assert_nested_direct(&guarded);
    assert!(compile(&guarded).artifacts.source.contains("ELSE v_grid"));
}

#[test]
fn nested_write_keeps_the_existence_test_when_a_key_can_be_absent() {
    assert_nested_tested(&nested_model("1..2", "9", ""));
    assert_nested_tested(&nested_model("1..2", "q", ""));
    let literal = nested_model("nodes", "q", "").replace(
        "{p in nodes |-> {q in nodes |-> 0}}",
        "{1: {1: 0}, 2: {1: 0}, 3: {1: 0}}",
    );
    assert_nested_tested(&literal);
    assert_nested_tested(&nested_model(
        "nodes",
        "q",
        "choose p in nodes { next { grid'[p] = {r in 1..2 |-> 2} } }\n",
    ));
    assert_nested_tested(&nested_model(
        "nodes",
        "q",
        "choose p in nodes { next { grid'[p][9] = 2 } }\n",
    ));
}

fn swap_model(choices: &str) -> String {
    format!(
        "const nodes = 1..3\nstate grid[nodes]: Map(Int, Int)\ninit {{ grid = {{p in nodes |-> {{q in nodes |-> 0}}}} }}\naction swap(p: Int, q: Int) {{ next {{ grid'[q][p] = 1\ngrid'[p][q] = 2 }} }}\nstep {{ choose {{ {choices}\nnext {{}} }} }}\nspec main {{}}\n"
    )
}

#[test]
fn overlap_check_is_dropped_when_the_caller_removes_one_key_from_the_other() {
    for choices in [
        "choose p in nodes { choose q in nodes - {p} { swap(p, q) } }",
        "choose p in nodes { choose q in set.remove(nodes, p) { swap(p, q) } }",
    ] {
        let output = compile(&swap_model(choices)).artifacts.source;
        assert!(
            !output.contains("indexed update targets overlap"),
            "{output}"
        );
        assert!(output.contains("[v_grid EXCEPT !["), "{output}");
    }
}

#[test]
fn overlap_check_stays_when_one_call_can_pass_equal_keys() {
    for choices in [
        "choose p in nodes { choose q in nodes { swap(p, q) } }",
        "choose p in nodes { choose q in nodes - {p} { swap(p, q) } }\nchoose p in nodes { swap(p, p) }",
        "choose p in nodes { choose r in nodes { choose q in nodes - {r} { swap(p, q) } } }",
    ] {
        let output = compile(&swap_model(choices)).artifacts.source;
        assert!(
            output.contains("indexed update targets overlap"),
            "{output}"
        );
    }
}

mod tool_tlc;

#[test]
fn constant_lists_range_checks_and_proved_picks_emit_less_work() {
    let compiled = compile(
        "const nodes = 0..2
const pairs = {(i, 0) for i in nodes}
state held[nodes]: Set((Int, Int))
state mark[nodes]: Int
init {
  held |-> set.empty()
  mark |-> 1
}
step {
  choose key in nodes {
    next { mark'[key] = mark[key] }
  }
}
fn first() -> (Int, Int) { set.to_list(pairs)[0] }
fn marked() -> Int {
  if any i in nodes { mark[i] == 1 } { pick {i in nodes | mark[i] == 1} } else { 0 }
}
invariant shape {
  all i in nodes { held[i] subseteq pairs } && (first() == (0, 0) || marked() == 0)
}
spec main {}
",
    );
    let output = &compiled.artifacts.source;
    assert!(output.contains("\nTaliaConstant_0 =="), "{output}");
    assert!(
        output.contains("[def_nodes -> (SUBSET def_pairs)]"),
        "{output}"
    );
    assert_eq!(output.matches("\\E ").count(), 2, "{output}");
}

const SUBSET_MODEL: &str = "
type Id {
  A
  B
  C
}
param ids: Set(Id)
param wider: Set(Id)
state open: Set(Id)
state rows[ids]: Int
init {
  open = {}
  rows |-> 0
}
action enter(t: Id) {
  require t notin open
  next { open' = open union {t} }
}
action bump(t: Id) {
  require t in open
  next { rows'[t] = rows[t] + 1 }
}
action leave(t: Id) {
  require t in open
  let rest = open - {t}
  next { open' = rest }
}
step {
  choose {
    choose t in ENTRY { enter(t) }
    choose t in open { bump(t) }
    choose t in open { leave(t) }
  }
}
scenario inputs {
  ids = {A, B}
  wider = {A, B, C}
}
spec main {
  run inputs
}
";

#[test]
fn a_set_state_inside_a_fixed_domain_proves_its_members() {
    let source = SUBSET_MODEL.replace("ENTRY", "ids");
    let output = compile(&source).artifacts.source;
    assert!(!output.contains("map lookup key is absent"), "{output}");
    assert!(!output.contains(":> "), "{output}");
}

#[test]
fn a_set_state_that_gains_an_outside_member_keeps_its_checks() {
    let source = SUBSET_MODEL.replace("ENTRY", "wider");
    let output = compile(&source).artifacts.source;
    assert!(
        output.contains("indexed update is outside the fixed domain"),
        "{output}"
    );
    let checked = check::check(parser::parse("fixed-keys.tal", &source).unwrap()).unwrap();
    let options = backend::CompileOptions {
        tla_passes: backend::TlaPasses {
            simplify: false,
            ..Default::default()
        },
        ..Default::default()
    };
    let plain = backend::compile_with_options(&checked, "Model", options)
        .unwrap()
        .artifacts
        .source;
    assert!(
        plain.contains("indexed update is outside the fixed domain"),
        "{plain}"
    );
    assert!(plain.contains("map lookup key is absent"), "{plain}");
}

#[test]
fn an_index_in_a_sorted_constant_list_is_one_table() {
    let source = "
param keys: Set(Int)
state x: Int
init { x = 0 }
fn position(k: Int) -> Int { list.index_of(set.to_list(keys), k) }
action step_one {
  next { x' = position(2) }
}
step { choose { step_one } }
scenario inputs { keys = {1, 2, 3} }
spec main { run inputs }
";
    let output = compile(source).artifacts.source;
    assert!(output.contains("\nTaliaConstant_0 =="), "{output}");
    assert!(
        output.contains("list.index_of element is absent"),
        "{output}"
    );
}

fn chosen_model(init: &str, more: &str, choices: &str) -> String {
    format!(
        "param n: Int
assume positive {{ n >= 1 }}
const procs = 1..n
const wider = 1..(n + 1)
state corr: Set(Int)
state pc[procs]: Int
{more}
init {{
  {init}
  pc = {{i in procs |-> 0}}
}}
action step_of(self: 1..n) {{
  require pc[self] == 0
  next {{ pc'[self] = 1 }}
}}
step {{
  choose {{
    choose self in corr {{ step_of(self) }}
    {choices}
  }}
}}
scenario inputs {{ n = 3 }}
spec main {{ run inputs }}
"
    )
}

fn assert_chosen_direct(source: &str) {
    let output = compile(source).artifacts.source;
    assert!(!output.contains("map lookup key is absent"), "{output}");
    assert!(
        !output.contains("indexed update is outside the fixed domain"),
        "{output}"
    );
    assert!(
        !output.contains("self is outside its declared range"),
        "{output}"
    );
}

fn assert_chosen_checked(source: &str) {
    let output = compile(source).artifacts.source;
    assert!(output.contains("map lookup key is absent"), "{output}");
    assert!(
        output.contains("self is outside its declared range"),
        "{output}"
    );
}

#[test]
fn a_state_chosen_from_the_subsets_of_a_constant_proves_its_members_and_their_range() {
    for (domain, more) in [
        ("set.subsets(procs)", ""),
        ("{s in set.subsets(procs) | s.size == n - 1}", ""),
        (
            "quorums",
            "const quorums = {s in set.subsets(procs) | s.size == n - 1}",
        ),
    ] {
        let init = format!("choose c in {domain} {{ corr = c }}");
        assert_chosen_direct(&chosen_model(&init, more, ""));
    }
    let init = "choose c in set.subsets(procs) { corr = c }";
    assert_chosen_direct(&chosen_model(
        init,
        "action drop(i: Int) { next { corr' = corr - {i} } }
action again { choose c in set.subsets(procs) { next { corr' = c } } }",
        "choose i in wider { drop(i) }\nagain",
    ));
}

#[test]
fn a_state_that_gains_a_member_outside_the_subsets_keeps_its_checks() {
    let init = "choose c in set.subsets(procs) { corr = c }";
    assert_chosen_checked(&chosen_model(
        init,
        "action grow { next { corr' = corr union {n + 1} } }",
        "grow",
    ));
    assert_chosen_checked(&chosen_model(
        init,
        "action grow { choose c in set.subsets(wider) { next { corr' = c } } }",
        "grow",
    ));
}

#[test]
fn the_subsets_of_a_state_give_no_fact() {
    assert_chosen_checked(&chosen_model(
        "corr = {}\n  pool = procs",
        "state pool: Set(Int)
action shrink { next { pool' = pool - {1} } }
action pick { choose c in set.subsets(pool) { next { corr' = c } } }",
        "shrink\npick",
    ));
}

#[test]
fn a_subsets_fact_holds_only_for_the_binder_of_its_choose() {
    assert_chosen_checked(&chosen_model(
        "choose c in set.subsets(procs) { corr = c }",
        "action other { choose c in set.subsets(wider) { next { corr' = c } } }",
        "other",
    ));
    assert_chosen_checked(&chosen_model(
        "choose c in set.subsets(procs) { corr = c }",
        "action other { choose c in set.subsets(procs) { choose d in set.subsets(wider) { next { corr' = d } } } }",
        "other",
    ));
}
