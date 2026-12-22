use super::*;

const SHADOW: &str = "the binder k hides the declaration k, which the index set of cs (0 .. k) reads; rename the binder";

const STEP: &str = "step { choose i in 0..1 { cs[i].go } }";

fn model(head: &str, set: &str, body: &str, tail: &str) -> Vec<(&'static str, String)> {
    let main = format!("use cell\n\n{head}\n\ninst cs[i in {set}] = cell()\n\n{body}{tail}");
    vec![("main.tal", main), ("cell.tal", CELL.to_string())]
}

fn property(head: &str, set: &str, body: &str) -> Vec<(&'static str, String)> {
    let body = format!("{STEP}\n\ninvariant p {{\n  {body}\n}}\n");
    model(head, set, &body, "")
}

fn refused_read(name: &str, files: Vec<(&'static str, String)>, place: &str, text: &str) {
    refused(
        name,
        files,
        &format!("main.tal:{place}"),
        &format!("cs[7].Red: {text}"),
    );
}

const CONST: &str = "const k = 1";

#[test]
fn a_shared_member_under_a_binder_that_hides_a_name_of_the_index_set_is_refused() {
    let cases = [
        ("all", "all k in 0..0 { cs[7].Red == cs.Red }", "10:19"),
        ("any", "any k in 0..0 { cs[7].Red == cs.Red }", "10:19"),
        (
            "filter",
            "{k in 0..1 | cs[7].Red == cs.Red} == 0..1",
            "10:16",
        ),
        ("image", "{cs[7].Red for k in 0..1} == {cs.Red}", "10:4"),
        ("map", "{k in 0..1 |-> cs[7].Red}[0] == cs.Red", "10:18"),
        ("let", "let k = 0\n  cs[7].Red == cs.Red", "11:3"),
        (
            "lambda",
            "all(0..0, fn(k) { cs[7].Red == cs.Red })",
            "10:21",
        ),
        (
            "case",
            "case Some(0) {\n    Some(value: k) -> cs[7].Red == cs.Red\n    None           -> True\n  }",
            "11:23",
        ),
    ];
    for (name, body, place) in cases {
        let files = property(CONST, "0..k", body);
        refused_read(&format!("shadow-{name}"), files, place, SHADOW);
    }
    let action = |body: &str| format!("action t{body}\n\nstep {{ t(0) }}\n");
    let cases = [
        (
            "fn",
            format!("fn t(k: Int) -> Bool {{ cs[7].Red == cs.Red }}\n\n{STEP}\n\ninvariant p {{ t(0) }}\n"),
            "7:24",
        ),
        (
            "parameter",
            action("(k: Int) {\n  require cs[7].Red == cs.Red\n  choose i in 0..1 { cs[i].go }\n}"),
            "8:11",
        ),
        (
            "choose",
            "action t {\n  choose k in 0..0 {\n    require cs[7].Red == cs.Red\n    choose i in 0..1 { cs[i].go }\n  }\n}\n\nstep { t }\n".to_string(),
            "9:13",
        ),
        (
            "statement-let",
            "action t {\n  let k = 0\n  require cs[7].Red == cs.Red\n  choose i in 0..1 { cs[i].go }\n}\n\nstep { t }\n".to_string(),
            "9:11",
        ),
    ];
    for (name, body, place) in cases {
        let files = model(CONST, "0..k", &body, "");
        refused_read(&format!("shadow-{name}"), files, place, SHADOW);
    }
}

#[test]
fn a_binder_with_the_name_of_any_name_of_the_index_set_is_refused() {
    let scenario = |name: &str, value: &str| format!("\nscenario one {{\n  {name} = {value}\n}}\n");
    let hidden = |name: &str, set: &str| {
        format!(
            "the binder {name} hides the declaration {name}, which the index set of cs ({set}) reads; rename the binder"
        )
    };
    let all = |name: &str| format!("all {name} in 0..0 {{ cs[7].Red == cs.Red }}");
    let body = |name: &str| format!("{STEP}\n\ninvariant p {{\n  {}\n}}\n", all(name));
    let cases = [
        (
            "param",
            "param k: Int",
            "0..k",
            "k",
            scenario("k", "1"),
            "10:19",
            "0 .. k",
        ),
        (
            "fn",
            "fn top() -> Int { 1 }",
            "0..top()",
            "top",
            String::new(),
            "10:21",
            "0 .. top()",
        ),
        (
            "derived",
            "derived top = 1",
            "0..top",
            "top",
            String::new(),
            "10:21",
            "0 .. top",
        ),
        (
            "set",
            "param nodes: Set(Int)",
            "nodes",
            "nodes",
            scenario("nodes", "{0, 1}"),
            "10:23",
            "nodes",
        ),
    ];
    for (name, head, set, binder, tail, place, text) in cases {
        let files = model(head, set, &body(binder), &tail);
        refused_read(
            &format!("shadow-name-{name}"),
            files,
            place,
            &hidden(binder, text),
        );
    }
    let set = "0..(set.size({x in 0..k | x >= 0}) - 1)";
    refused_read(
        "shadow-name-binder",
        property(CONST, set, &all("x")),
        "10:19",
        "the binder x has the name of a binder of the index set of cs (0 .. (set.size({x in 0 .. k | x >= 0}) - 1)); rename the binder",
    );
}

fn outer(binder: &str) -> (String, &'static str) {
    let outer = format!(
        "use cell

const k = 1

inst cs[i in 0..k] = cell()

step {{ choose i in 0..1 {{ cs[i].go }} }}

invariant p {{ all {binder} in 0..0 {{ cs[7].Red == cs.Red }} }}
"
    );
    let main = "use outer\n\ninst o = outer()\n\nstep { choose i in 0..1 { o.cs[i].go } }\n";
    (outer, main)
}

#[test]
fn a_module_alone_and_under_inst_refuse_the_same_read() {
    let (module, main) = outer("k");
    let alone = vec![("main.tal", module.clone()), ("cell.tal", CELL.to_string())];
    refused_read("shadow-alone", alone, "9:31", SHADOW);
    let files = [
        ("main.tal", main),
        ("outer.tal", module.as_str()),
        ("cell.tal", CELL),
    ];
    let message = error("path-indices-shadow-under", &files);
    assert!(
        message.contains("outer.tal") && message.contains(&format!("9:31: cs[7].Red: {SHADOW}")),
        "{message}"
    );
}

fn controls() -> Vec<(
    &'static str,
    Vec<(&'static str, String)>,
    &'static str,
    &'static str,
)> {
    let (module, main) = outer("j");
    vec![
        (
            "other",
            property(CONST, "0..k", "all j in 0..0 { cs[7].Red == cs.Red }"),
            "p",
            "ToolError",
        ),
        (
            "unread",
            property(CONST, "0..1", "all k in 0..0 { cs[7].Red == cs.Red }"),
            "p",
            "ToolError",
        ),
        (
            "unread-ok",
            property(CONST, "0..1", "all k in 0..0 { cs[1].Red == cs.Red }"),
            "p",
            "Holds",
        ),
        (
            "index-name",
            property(CONST, "0..k", "all i in 0..0 { cs[7].Red == cs.Red }"),
            "p",
            "ToolError",
        ),
        (
            "state",
            property(CONST, "0..k", "all k in 0..0 { cs[7].c == cs.Red }"),
            "p",
            "ToolError",
        ),
        (
            "under",
            vec![
                ("main.tal", main.to_string()),
                ("outer.tal", module),
                ("cell.tal", CELL.to_string()),
            ],
            "o.p",
            "ToolError",
        ),
    ]
}

pub(super) fn assert_controls(arguments: &[&str]) {
    for (name, files, job, expected) in controls() {
        let name = format!("path-indices-shadow-{}-{name}", arguments[1]);
        let verdicts = run(&name, &borrowed(&files), arguments);
        assert_eq!(
            verdicts.get(job).map(String::as_str),
            Some(expected),
            "{name}: {verdicts:?}"
        );
    }
}

#[test]
fn a_binder_that_hides_no_name_of_the_index_set_keeps_the_verdict() {
    assert_controls(&["--engine", "native"]);
}
