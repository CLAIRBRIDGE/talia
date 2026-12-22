use super::engines::{ENGINES, tools_available};
use crate::support;
use serde_json::Value;
use std::io::Read;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const TREE: &str = "type Tree {\n  Leaf\n  Node(child: Tree)\n}\n";
const STEPS: &str = "state x: 0..1\ninit { x = 0 }\naction go { next { x' = 1 } }\nstep { go }\ninvariant small { x <= 1 }\n";
const RESIDENT_LIMIT_KB: u64 = 3 * 1024 * 1024;

struct Run {
    code: Option<i32>,
    stdout: String,
    text: String,
}

fn write_model(name: &str, text: &str) -> String {
    let folder = std::env::temp_dir().join(format!(
        "talia-recursive-records-{}-{}",
        std::process::id(),
        crate::support::test_name()
    ));
    std::fs::create_dir_all(&folder).unwrap();
    let path = folder.join(format!("{name}.tal"));
    std::fs::write(&path, text).unwrap();
    path.to_string_lossy().into_owned()
}

fn resident_kb(pid: u32) -> Option<u64> {
    let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let line = status.lines().find(|line| line.starts_with("VmRSS:"))?;
    line.split_whitespace().nth(1)?.parse().ok()
}

fn run(path: &str, engine: &str, json: bool) -> Run {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", path, "--engine", engine])
        .args(["--length", "3", "--timeout", "60", "--memory-limit", "2048"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if json {
        command.arg("--json");
    }
    if engine == "tlc" {
        command.args(["--workers", "1"]);
    }
    let mut child = command.spawn().unwrap();
    let mut stdout = child.stdout.take().unwrap();
    let mut stderr = child.stderr.take().unwrap();
    let out = std::thread::spawn(move || {
        let mut text = String::new();
        stdout.read_to_string(&mut text).unwrap();
        text
    });
    let err = std::thread::spawn(move || {
        let mut text = String::new();
        stderr.read_to_string(&mut text).unwrap();
        text
    });
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        let resident = resident_kb(child.id()).unwrap_or(0);
        if resident > RESIDENT_LIMIT_KB || started.elapsed() > Duration::from_secs(180) {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!(
                "{path} on {engine}: ended by the test after {:?} at {resident} kB resident",
                started.elapsed()
            );
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let stdout = out.join().unwrap();
    let text = stdout.clone() + &err.join().unwrap();
    Run {
        code: status.code(),
        stdout,
        text,
    }
}

fn refused_on_each_engine(name: &str, model: &str, place: &str, message: &str) {
    let path = write_model(name, model);
    for engine in ENGINES {
        let result = run(&path, engine, false);
        let expected = format!("{path}:{place}: {message}");
        assert_eq!(result.code, Some(2), "{name} on {engine}: {}", result.text);
        assert!(
            result.text.contains(&expected),
            "{name} on {engine}: expected `{expected}` in {}",
            result.text
        );
    }
}

fn recursive(name: &str, record: &str) -> String {
    format!(
        "the type of {name} contains the record {record}, which contains itself; a declared value cannot have a recursive type"
    )
}

#[test]
fn the_checker_refuses_each_declaration_whose_type_contains_a_recursive_record() {
    let declarations = [
        (
            "param_tree",
            "param p: Tree",
            "scenario s { p = Leaf }\n",
            "p",
        ),
        (
            "param_set",
            "param p: Set(Tree)",
            "scenario s { p = {Leaf} }\n",
            "p",
        ),
        (
            "param_key",
            "param p: Map(Tree, 0..2)",
            "scenario s { p = {Leaf: 1} }\n",
            "p",
        ),
        (
            "param_value",
            "param p: Map(0..1, Tree)",
            "scenario s { p = {0: Leaf} }\n",
            "p",
        ),
        (
            "param_list",
            "param p: List(Tree)",
            "scenario s { p = [Leaf] }\n",
            "p",
        ),
        (
            "param_tuple",
            "param p: (Int, Tree)",
            "scenario s { p = (0, Leaf) }\n",
            "p",
        ),
        (
            "param_option",
            "param p: Tree?",
            "scenario s { p = None }\n",
            "p",
        ),
        (
            "update_parameter",
            "update grow(t: Tree) { x' = 0 }",
            "",
            "grow",
        ),
        ("const_tree", "const c = Node(child: Leaf)", "", "c"),
        ("derived_tree", "derived d = Node(child: Leaf)", "", "d"),
        (
            "action_parameter",
            "action grow(t: Tree) { next { x' = 0 } }",
            "",
            "grow",
        ),
    ];
    for (name, declaration, scenario, symbol) in declarations {
        let model =
            format!("{TREE}{declaration}\n{STEPS}{scenario}spec main {{ allow Deadlock }}\n");
        refused_on_each_engine(name, &model, "5:1", &recursive(symbol, "Tree"));
    }
}

#[test]
fn the_checker_refuses_records_that_reach_themselves_through_another_record() {
    let model = format!(
        "type A {{\n  NoA\n  HasB(b: B)\n}}\ntype B {{\n  NoB\n  HasA(a: A)\n}}\nparam p: A\n{STEPS}scenario s {{ p = NoA }}\nspec main {{ allow Deadlock }}\n"
    );
    refused_on_each_engine("param_mutual", &model, "9:1", &recursive("p", "A"));
}

#[test]
fn the_checker_refuses_a_value_order_on_a_record_that_contains_itself() {
    let chain = format!(
        "type Chain {{ Chain(v: Int, rest: Chain) }}\nfn least(s: Set(Chain)) -> Chain {{ set.min(s) }}\n{STEPS}spec main {{ allow Deadlock }}\n"
    );
    refused_on_each_engine(
        "ordered_chain",
        &chain,
        "2:36",
        "set.min needs an order on Chain, which is not defined yet; a record that contains itself has none",
    );
    let tree = format!(
        "{TREE}fn least(s: Set(Tree)) -> Tree {{ set.min(s) }}\n{STEPS}spec main {{ allow Deadlock }}\n"
    );
    refused_on_each_engine(
        "ordered_tree",
        &tree,
        "5:34",
        "set.min needs an order on Tree, which is not defined yet",
    );
}

#[test]
fn the_checker_refuses_a_module_parameter_of_a_recursive_record_with_its_own_name() {
    write_model(
        "cell",
        &format!("pub {TREE}param start: Tree\nstate c: 0..1\ninit {{ c = 0 }}\n"),
    );
    let path = write_model(
        "module_parameter",
        &format!(
            "use cell *\ninst k = cell(start = Leaf)\n{STEPS}spec main {{ allow Deadlock }}\n"
        ),
    );
    for engine in ENGINES {
        let result = run(&path, engine, false);
        let expected = format!(":5:14: {}", recursive("k.start", "Tree"));
        assert_eq!(result.code, Some(2), "{engine}: {}", result.text);
        assert!(
            result.text.contains(&expected),
            "{engine}: expected `{expected}` in {}",
            result.text
        );
    }
}

#[test]
fn a_channel_of_a_recursive_record_keeps_the_state_message() {
    let path = write_model(
        "channel",
        &format!(
            "use talia:channel\n{TREE}inst q = channel(msg = Tree, cap = 2)\n{STEPS}spec main {{ allow Deadlock }}\n"
        ),
    );
    for engine in ENGINES {
        let result = run(&path, engine, false);
        assert_eq!(result.code, Some(2), "{engine}: {}", result.text);
        assert!(
            result.text.contains(
                "talia:channel[q]:4:5: cannot infer complete record field types for q.buffer; add field annotations or constrain its model uses"
            ),
            "{engine}: {}",
            result.text
        );
    }
}

#[test]
fn a_state_of_a_recursive_record_keeps_its_message() {
    let model = format!(
        "{TREE}state t: Tree\nstate x: 0..1\ninit {{ x = 0\n  t = Leaf }}\naction go {{ next {{ x' = 1 }} }}\nstep {{ go }}\nspec main {{ allow Deadlock }}\n"
    );
    refused_on_each_engine(
        "state_tree",
        &model,
        "5:1",
        "cannot infer complete record field types for t; add field annotations or constrain its model uses",
    );
}

fn report(path: &str, engine: &str) -> Value {
    let result = run(path, engine, true);
    serde_json::from_str(&result.stdout)
        .unwrap_or_else(|error| panic!("{path} on {engine}: {error}: {}", result.text))
}

fn job<'a>(report: &'a Value, property: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("job {property}: {report:#}"))
}

fn apalache_refuses(path: &str, place: &str, record: &str) {
    let result = run(path, "apalache", false);
    let expected = format!(
        "{path}:{place}: the type {record} contains itself; a recursive type is not supported on the Apalache engine yet"
    );
    assert_eq!(result.code, Some(2), "{}", result.text);
    assert!(
        result.text.contains(&expected),
        "expected `{expected}` in {}",
        result.text
    );
}

fn range_model(name: &str, record: &str, built: &str) -> String {
    write_model(
        name,
        &format!("{record}{STEPS}invariant built {{ {built} }}\nspec main {{ allow Deadlock }}\n"),
    )
}

fn range_error(report: &Value, engine: &str, message: &str) {
    range_error_named(report, engine, "built", message);
}

fn range_error_named(report: &Value, engine: &str, property: &str, message: &str) {
    let built = job(report, property);
    assert_eq!(built["actual"], "ToolError", "{engine}: {report:#}");
    assert!(
        built.to_string().contains(message),
        "{engine}: expected `{message}` in {built:#}"
    );
}

#[test]
fn z3_refuses_equality_of_a_recursive_record_that_holds_a_list() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "z3_refuses_equality_of_a_recursive_record_that_holds_a_list",
    ) {
        return;
    }
    let model = format!(
        "type Tree {{\n  Leaf\n  Node(items: List(Int), child: Tree)\n}}\n{STEPS}invariant listed {{ Node(items: [x], child: Leaf) != Leaf }}\nspec main {{ allow Deadlock }}\n"
    );
    let path = write_model("expression_list", &model);
    let native = report(&path, "native");
    assert_eq!(job(&native, "listed")["actual"], "Holds", "{native:#}");
    let symbolic = report(&path, "symbolic");
    let listed = job(&symbolic, "listed");
    assert_eq!(listed["actual"], "ToolError", "{symbolic:#}");
    assert!(
        listed.to_string().contains(
            "not supported on the symbolic engine (Z3) yet: equality of the record Tree, which contains itself and holds a list or a map"
        ),
        "{listed:#}"
    );
}

fn holds_and_fails(path: &str) {
    for engine in ["native", "tlc"] {
        let report = report(path, engine);
        assert_eq!(
            job(&report, "p0")["actual"],
            "Holds",
            "{path} on {engine}: {report:#}"
        );
        let fails = job(&report, "p1");
        assert_eq!(
            fails["actual"], "Counterexample",
            "{path} on {engine}: {report:#}"
        );
        assert_eq!(
            fails["replay"]["checked"], true,
            "{path} on {engine}: {fails:#}"
        );
    }
}

fn symbolic_refuses(path: &str, message: &str) {
    let report = report(path, "symbolic");
    let p0 = job(&report, "p0");
    assert_eq!(p0["actual"], "ToolError", "{report:#}");
    assert!(
        p0.to_string().contains(message),
        "expected `{message}` in {p0:#}"
    );
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_range_beside_a_recursive_map_or_tuple_field_is_checked_where_the_record_is_built() {
        if !tools_available(
            "a_range_beside_a_recursive_map_or_tuple_field_is_checked_where_the_record_is_built",
        ) {
            return;
        }
        let map = "type Tree {\n  Leaf\n  Node(kids: Map(0..1, Tree))\n}\n";
        let tuple = "type Tree {\n  Leaf\n  Node(pair: (0..3, Tree))\n}\n";
        let set = "type Tree {\n  Leaf\n  Node(kids: Set(Tree))\n}\n";
        let set_holds = range_model("set_holds", set, "Node(kids: {Leaf}) != Leaf");
        let map_holds = range_model("map_holds", map, "Node(kids: {x: Leaf}) != Leaf");
        let tuple_holds = range_model("tuple_holds", tuple, "Node(pair: (x, Leaf)) != Leaf");
        let map_fails = range_model(
            "map_fails",
            map,
            "Node(kids: {0: Node(kids: {x + 1: Leaf})}) != Leaf",
        );
        let tuple_fails = range_model(
            "tuple_fails",
            tuple,
            "Node(pair: (0, Node(pair: (x + 3, Leaf)))) != Leaf",
        );
        for engine in ["native", "tlc"] {
            for path in [&set_holds, &map_holds, &tuple_holds] {
                assert_eq!(
                    job(&report(path, engine), "built")["actual"],
                    "Holds",
                    "{path} on {engine}"
                );
            }
            range_error(
                &report(&map_fails, engine),
                engine,
                "10:45: kids is outside its declared range",
            );
            range_error(
                &report(&tuple_fails, engine),
                engine,
                "10:45: pair is outside its declared range",
            );
        }
        for path in [
            &set_holds,
            &map_holds,
            &tuple_holds,
            &map_fails,
            &tuple_fails,
        ] {
            range_error(
                &report(path, "symbolic"),
                "symbolic",
                "1:1: not supported on --engine symbolic yet: recursive collection datatype",
            );
        }
        apalache_refuses(&map_holds, "10:34", "Tree");
        apalache_refuses(&tuple_holds, "10:34", "Tree");
    }

    #[test]
    fn a_fn_signature_of_a_recursive_record_gets_verdicts() {
        if !tools_available("a_fn_signature_of_a_recursive_record_gets_verdicts") {
            return;
        }
        let models = [
            (
                "fn_result",
                r#"type Tree {
  Leaf
  Node(child: Tree)
}
fn make() -> Tree { Node(child: Leaf) }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant holds_f { make() != Leaf }
invariant fails_f { make() == Leaf || x == 1 }
spec main { allow Deadlock }
"#,
                "5:33",
                "Tree",
            ),
            (
                "fn_result_int_parameter",
                r#"type Tree {
  Leaf
  Node(child: Tree)
}
fn grow(n: Int) -> Tree { if n == 0 { Leaf } else { Node(child: Leaf) } }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant holds_f { grow(x) == Leaf || x == 1 }
invariant fails_f { grow(x) == Leaf }
spec main { allow Deadlock }
"#,
                "5:39",
                "Tree",
            ),
            (
                "fn_parameter",
                r#"type Tree {
  Leaf
  Node(child: Tree)
}
fn leafy(t: Tree) -> Bool { t == Leaf }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant holds_f { !leafy(if x == 0 { Node(child: Leaf) } else { Node(child: Node(child: Leaf)) }) }
invariant fails_f { leafy(if x == 0 { Leaf } else { Node(child: Leaf) }) }
spec main { allow Deadlock }
"#,
                "5:34",
                "Tree",
            ),
            (
                "fn_parameter_and_result",
                r#"type Tree {
  Leaf
  Node(child: Tree)
}
fn grow(t: Tree) -> Tree { Node(child: t) }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant holds_f { grow(if x == 0 { Leaf } else { Node(child: Leaf) }) != Leaf }
invariant fails_f { grow(Leaf) == grow(if x == 0 { Leaf } else { Node(child: Leaf) }) }
spec main { allow Deadlock }
"#,
                "5:28",
                "Tree",
            ),
            (
                "fn_generic",
                r#"type Tree {
  Leaf
  Node(child: Tree)
}
fn same(v: a) -> a { v }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant holds_f { same(if x == 0 { Node(child: Leaf) } else { Leaf }) != Leaf || x == 1 }
invariant fails_f { same(if x == 0 { Node(child: Leaf) } else { Leaf }) != Leaf }
spec main { allow Deadlock }
"#,
                "10:50",
                "Tree",
            ),
        ];
        for (name, model, place, record) in models {
            let path = write_model(name, model);
            for (engine, holds) in [
                ("native", "Holds"),
                ("tlc", "Holds"),
                ("symbolic", "BoundedHolds"),
            ] {
                let report = report(&path, engine);
                assert_eq!(
                    job(&report, "holds_f")["actual"],
                    holds,
                    "{name} on {engine}: {report:#}"
                );
                let fails = job(&report, "fails_f");
                assert_eq!(
                    fails["actual"], "Counterexample",
                    "{name} on {engine}: {report:#}"
                );
                assert_eq!(
                    fails["replay"]["checked"], true,
                    "{name} on {engine}: {fails:#}"
                );
            }
            apalache_refuses(&path, place, record);
        }
    }

    #[test]
    fn a_range_inside_a_recursive_record_is_checked_where_the_record_is_built() {
        if !tools_available(
            "a_range_inside_a_recursive_record_is_checked_where_the_record_is_built",
        ) {
            return;
        }
        let chain = "type Chain {\n  Nil\n  Cons(v: 0..2, rest: Chain)\n}\n";
        let outer = range_model(
            "chain_outer",
            chain,
            "Cons(v: x + 2, rest: Cons(v: x, rest: Nil)) != Nil",
        );
        let nested = range_model(
            "chain_nested",
            chain,
            "Cons(v: 0, rest: Cons(v: x + 2, rest: Nil)) != Nil",
        );
        for engine in ["native", "tlc", "symbolic"] {
            range_error(
                &report(&outer, engine),
                engine,
                "10:27: v is outside its declared range",
            );
            range_error(
                &report(&nested, engine),
                engine,
                "10:44: v is outside its declared range",
            );
        }
        apalache_refuses(&outer, "10:57", "Chain");
    }

    #[test]
    fn an_empty_map_keyed_by_a_record_with_no_value_gets_verdicts_in_a_fn() {
        if !tools_available("an_empty_map_keyed_by_a_record_with_no_value_gets_verdicts_in_a_fn") {
            return;
        }
        let path = write_model(
            "chain_map",
            r#"type Chain { Chain(v: 0..2, rest: Chain) }
fn empty(m: Map(Chain, Int)) -> Bool { m == {:} }
fn none(s: Set(Chain)) -> Bool { s == {} }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant small { x <= 1 }
invariant p0 { empty({:}) && none({}) }
invariant p1 { !empty({:}) || x == 0 }
spec main { allow Deadlock }
"#,
        );
        holds_and_fails(&path);
        symbolic_refuses(
            &path,
            "1:1: not supported on the symbolic engine (Z3) yet: the record Chain has no finite value",
        );
        apalache_refuses(&path, "2:1", "Chain");
    }

    #[test]
    fn z3_refuses_a_record_with_no_finite_value() {
        if !tools_available("z3_refuses_a_record_with_no_finite_value") {
            return;
        }
        let path = write_model(
            "no_finite_value",
            r#"type Chain { Chain(v: Int, rest: Chain) }
fn keep(c: Chain) -> Bool { True }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant small { x <= 1 }
spec main { allow Deadlock }
"#,
        );
        for engine in ["native", "tlc"] {
            assert_eq!(
                job(&report(&path, engine), "small")["actual"],
                "Holds",
                "{engine}"
            );
        }
        let symbolic = report(&path, "symbolic");
        let small = job(&symbolic, "small");
        assert_eq!(small["actual"], "ToolError", "{symbolic:#}");
        assert!(
        small.to_string().contains("1:1: not supported on the symbolic engine (Z3) yet: the record Chain has no finite value"),
        "{small:#}"
    );
        apalache_refuses(&path, "2:1", "Chain");
    }

    #[test]
    fn a_recursive_record_inside_an_expression_gets_verdicts() {
        if !tools_available("a_recursive_record_inside_an_expression_gets_verdicts") {
            return;
        }
        let model = format!(
            "{TREE}{STEPS}invariant shaped {{ (if x == 0 {{ Node(child: Leaf) }} else {{ Leaf }}) != Leaf || x == 1 }}\nspec main {{ allow Deadlock }}\n"
        );
        let path = write_model("expression_tree", &model);
        for (engine, verdict) in [
            ("native", "Holds"),
            ("tlc", "Holds"),
            ("symbolic", "BoundedHolds"),
        ] {
            let report = report(&path, engine);
            assert_eq!(
                job(&report, "shaped")["actual"],
                verdict,
                "{engine}: {report:#}"
            );
        }
        apalache_refuses(&path, "10:45", "Tree");
        let violated = format!(
            "type Tree {{\n  Leaf\n  Node(s: Set(Int), child: Tree)\n}}\n{STEPS}invariant same {{ Node(s: {{0}}, child: Node(s: {{x}}, child: Leaf)) == Node(s: {{0}}, child: Node(s: {{0}}, child: Leaf)) }}\nspec main {{ allow Deadlock }}\n"
        );
        let path = write_model("expression_violated", &violated);
        for engine in ["native", "tlc", "symbolic"] {
            let report = report(&path, engine);
            let same = job(&report, "same");
            assert_eq!(same["actual"], "Counterexample", "{engine}: {report:#}");
            assert_eq!(same["replay"]["checked"], true, "{engine}: {same:#}");
        }
    }

    #[test]
    fn a_map_keyed_by_a_recursive_record_in_a_fn_gets_verdicts() {
        if !tools_available("a_map_keyed_by_a_recursive_record_in_a_fn_gets_verdicts") {
            return;
        }
        let path = write_model(
            "fn_map_key",
            r#"type Tree {
  Leaf
  Node(child: Tree)
}
fn get(m: Map(Tree, 0..3), t: Tree) -> Int { m[t] }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant p0 { get({Leaf: 1, Node(child: Leaf): 2}, Node(child: Leaf)) == 2 }
invariant p1 { get({Leaf: 1, Node(child: Leaf): 2}, (if x == 0 { Leaf } else { Node(child: Leaf) })) == 1 }
spec main {
  allow Deadlock
}
"#,
        );
        for (engine, holds) in [
            ("native", "Holds"),
            ("tlc", "Holds"),
            ("symbolic", "BoundedHolds"),
        ] {
            let report = report(&path, engine);
            assert_eq!(job(&report, "p0")["actual"], holds, "{engine}: {report:#}");
            assert_eq!(
                job(&report, "p1")["actual"],
                "Counterexample",
                "{engine}: {report:#}"
            );
        }
    }

    #[test]
    fn a_fn_argument_or_result_out_of_range_is_caught_where_it_is_built() {
        if !tools_available("a_fn_argument_or_result_out_of_range_is_caught_where_it_is_built") {
            return;
        }
        let argument = write_model(
            "fn_argument_range",
            r#"type Chain {
  Nil
  Cons(v: 0..2, rest: Chain)
}
fn first(c: Chain) -> Bool { c != Nil }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant built { first(Cons(v: 0, rest: Cons(v: x + 2, rest: Nil))) }
spec main { allow Deadlock }
"#,
        );
        let body = write_model(
            "fn_body_range",
            r#"type Chain {
  Nil
  Cons(v: 0..2, rest: Chain)
}
fn make(n: Int) -> Chain { Cons(v: 0, rest: Cons(v: n + 2, rest: Nil)) }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant built { make(x) != Nil }
spec main { allow Deadlock }
"#,
        );
        for engine in ["native", "tlc", "symbolic"] {
            range_error(
                &report(&argument, engine),
                engine,
                "10:50: v is outside its declared range",
            );
            range_error(
                &report(&body, engine),
                engine,
                "5:53: v is outside its declared range",
            );
        }
        apalache_refuses(&argument, "5:35", "Chain");
        apalache_refuses(&body, "5:66", "Chain");
    }

    #[test]
    fn a_pair_of_records_with_a_base_case_gets_verdicts_in_a_fn() {
        if !tools_available("a_pair_of_records_with_a_base_case_gets_verdicts_in_a_fn") {
            return;
        }
        let path = write_model(
            "pair_map",
            r#"type A {
  A(n: 0..3, b: B)
}
type B {
  NoB
  HasA(a: A)
}
fn empty(m: Map(A, Int)) -> Bool { m == {:} }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant small { x <= 1 }
invariant p0 { empty({:}) }
invariant p1 { !empty({:}) || x == 0 }
spec main { allow Deadlock }
"#,
        );
        holds_and_fails(&path);
        symbolic_refuses(
            &path,
            "1:1: not supported on --engine symbolic yet: recursive collection datatype",
        );
        apalache_refuses(&path, "8:41", "B");
        let unused = write_model(
            "pair_unused",
            r#"type A {
  A(n: 0..3, b: B)
}
type B {
  NoB
  HasA(a: A)
}
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant small { x <= 1 }
spec main { allow Deadlock }
"#,
        );
        let report = report(&unused, "symbolic");
        let small = job(&report, "small");
        assert_eq!(small["actual"], "ToolError", "{report:#}");
        assert!(
            small.to_string().contains(
                "1:1: not supported on --engine symbolic yet: recursive collection datatype"
            ),
            "{small:#}"
        );
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn the_lowering_ends_for_a_ranged_record_with_no_finite_value() {
        if support::skip_without(
            "Java/TLC",
            talia::trace::discover().is_ok(),
            "the_lowering_ends_for_a_ranged_record_with_no_finite_value",
        ) {
            return;
        }
        let path = write_model(
            "ranged_no_finite_value",
            r#"type Chain { Chain(v: 0..2, rest: Chain) }
fn grow(n: Int) -> Chain
  decreases n
{ Chain(v: n + 2, rest: grow(n - 1)) }
fn same(a: Chain, b: Chain) -> Bool { a == b }
state x: 0..1
init { x = 0 }
action go { next { x' = 1 } }
step { go }
invariant p0 { same(grow(x), grow(x)) }
spec main {
  allow Deadlock
}
"#,
        );
        for engine in ["native", "tlc"] {
            range_error_named(
                &report(&path, engine),
                engine,
                "p0",
                "4:25: recursive call to 'grow' has a negative decreases measure",
            );
        }
    }
}
