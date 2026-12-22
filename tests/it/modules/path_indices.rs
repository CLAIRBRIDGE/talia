use super::temporal_reads::{error, run};

mod shadow;
mod tool_tlc;

pub(super) const CELL: &str = "pub type Color {
  Red
  Green
}

pub state n: Int

pub state m[0..2]: Int

pub state c: Color

init {
  n = 0
  m |-> 0
  c = Red
}

pub fn f(x: Int) -> Int { x + n }

pub action bump(v: Int) {
  require v in 0..2
  next {
    n'    = v
    m'[2] = 1
  }
}

pub action go {
  next { n' = 1 }
}
";

const MID: &str = "use cell

inst b = cell()
";

const OUTER: &str = "use cell

inst bs[j in 0..1] = cell()

inst b = cell()
";

fn entry(used: &str, inst: &str, step: &str, invariant: &str, fair: &str) -> String {
    format!(
        "use {used}

inst {inst}

step {{ {step} }}

invariant p {{ {invariant} }}

spec main {{
  allow Deadlock
{fair}}}
"
    )
}

pub(super) fn nested(step: &str, invariant: &str, fair: &str) -> Vec<(&'static str, String)> {
    vec![
        ("main.tal", entry("mid", "o = mid()", step, invariant, fair)),
        ("mid.tal", MID.to_string()),
        ("cell.tal", CELL.to_string()),
    ]
}

pub(super) fn indexed(step: &str, invariant: &str, fair: &str) -> Vec<(&'static str, String)> {
    let inst = "cs[i in 0..1] = cell()";
    vec![
        ("main.tal", entry("cell", inst, step, invariant, fair)),
        ("cell.tal", CELL.to_string()),
    ]
}

fn deep(step: &str, invariant: &str) -> Vec<(&'static str, String)> {
    let inst = "os[i in 0..1] = outer()";
    vec![
        ("main.tal", entry("outer", inst, step, invariant, "")),
        ("outer.tal", OUTER.to_string()),
        ("cell.tal", CELL.to_string()),
    ]
}

fn borrowed<'a>(files: &'a [(&'static str, String)]) -> Vec<(&'static str, &'a str)> {
    files
        .iter()
        .map(|(file, text)| (*file, text.as_str()))
        .collect()
}

fn refused(name: &str, files: Vec<(&'static str, String)>, place: &str, text: &str) {
    let name = format!("path-indices-{name}");
    let message = error(&name, &borrowed(&files));
    assert!(
        message.contains(&format!("{place}: {text}")),
        "{name}: {message}"
    );
}

fn verdict(name: &str, files: Vec<(&'static str, String)>) -> String {
    let name = format!("path-indices-{name}");
    let verdicts = run(&name, &borrowed(&files), &["--engine", "native"]);
    verdicts
        .get("p")
        .unwrap_or_else(|| panic!("{name}: {verdicts:?}"))
        .clone()
}

const PLAIN_B: &str = "instance o.b is not indexed";
const TWO: &str = "wrong index count for instance cs; it takes one index";

#[test]
fn an_index_on_a_plain_inner_instance_is_refused() {
    let cases = [
        ("bare", nested("o.b[2].bump", "o.b.n != 2", ""), "5:8"),
        ("call", nested("o.b[1].bump()", "o.b.n != 1", ""), "5:8"),
        ("state", nested("o.b.go", "o.b[2].n != 1", ""), "7:15"),
        ("map", nested("o.b.bump(2)", "o.b[2].m != 1", ""), "7:15"),
        ("fn", nested("o.b.go", "f(o.b[1]) != 1", ""), "7:15"),
        (
            "fair",
            nested("o.b.go", "o.b.n != 1", "  fair o.b[2].go\n"),
            "11:8",
        ),
    ];
    for (name, files, place) in cases {
        refused(
            &format!("plain-{name}"),
            files,
            &format!("main.tal:{place}"),
            PLAIN_B,
        );
    }
    for (name, files) in [
        ("plain-call-ok", nested("o.b.bump(2)", "o.b.n != 2", "")),
        ("plain-map-ok", nested("o.b.bump(2)", "o.b.m[2] != 1", "")),
        ("plain-fn-ok", nested("o.b.go", "f(o.b, 1) != 1", "")),
    ] {
        assert_eq!(verdict(name, files), "Counterexample", "{name}");
    }
}

#[test]
fn a_second_index_on_one_instance_is_refused() {
    let any = "choose i in 0..1 { cs[i].go }";
    let cases = [
        ("bare", indexed("cs[0][1].bump", "cs[0].n != 1", ""), "5:8"),
        (
            "call",
            indexed("cs[0][1].bump()", "cs[0].n != 1", ""),
            "5:8",
        ),
        (
            "map",
            indexed("cs[0].bump(1)", "cs[0][1].m != 1", ""),
            "7:15",
        ),
        (
            "shared",
            indexed(any, "cs[0].c != cs[0][1].Red", ""),
            "7:26",
        ),
        (
            "fair",
            indexed(any, "cs[0].n != 1", "  fair cs[i][j].go\n"),
            "11:8",
        ),
    ];
    for (name, files, place) in cases {
        refused(
            &format!("two-{name}"),
            files,
            &format!("main.tal:{place}"),
            TWO,
        );
    }
    for (name, files) in [
        ("two-call-ok", indexed("cs[0].bump(1)", "cs[0].n != 1", "")),
        (
            "two-map-ok",
            indexed("cs[0].bump(1)", "cs[0].m[2] != 1", ""),
        ),
    ] {
        assert_eq!(verdict(name, files), "Counterexample", "{name}");
    }
}

#[test]
fn each_instance_inside_another_takes_its_own_index() {
    let needs = "indexed instance os.bs needs an index";
    let plain = "instance os.b is not indexed";
    let cases = [
        (
            "read",
            deep("os[0].bs[1].go", "os[0].bs.n == os[1].bs.n"),
            "7:15",
            needs,
        ),
        (
            "step",
            deep("os[0].bs.go", "os[0].bs[1].n != 1"),
            "5:8",
            needs,
        ),
        (
            "plain-read",
            deep("os[0].bs[1].go", "os[0].b[1].n != 1"),
            "7:15",
            plain,
        ),
        (
            "plain-step",
            deep("os[0].b[1].go", "os[0].b.n != 1"),
            "5:8",
            plain,
        ),
    ];
    for (name, files, place, text) in cases {
        refused(
            &format!("deep-{name}"),
            files,
            &format!("main.tal:{place}"),
            text,
        );
    }
    let step = "choose i in 0..1 { choose j in 0..1 { os[i].bs[j].go } }";
    let files = deep(step, "os[0].bs[1].n != 1 || os[0].b.n != 0");
    assert_eq!(verdict("deep-ok", files), "Counterexample");
}

#[test]
fn an_index_after_an_action_is_refused() {
    let any = "choose i in 0..1 { cs[i].go }";
    let cases = [
        (
            "bare",
            indexed("cs[0].bump[1]", "cs[0].n != 1", ""),
            "5:8",
            "a step line must call an action or a branch",
        ),
        (
            "inner",
            nested("o.b.bump[2]", "o.b.n != 2", ""),
            "5:8",
            "a step line must call an action or a branch",
        ),
        (
            "call",
            indexed("cs[0].bump[1](2)", "cs[0].n != 1", ""),
            "5:8",
            "a step line must call a named action",
        ),
        (
            "fair",
            indexed(any, "cs[0].n != 1", "  fair cs[i].go[j]\n"),
            "11:8",
            "fairness expects a named action",
        ),
    ];
    for (name, files, place, text) in cases {
        refused(
            &format!("after-{name}"),
            files,
            &format!("main.tal:{place}"),
            text,
        );
    }
}

#[test]
fn the_index_of_a_shared_member_is_checked() {
    let any = "choose i in 0..1 { cs[i].go }";
    let cases = [
        ("name", "cs[0].c != cs[zzz].Red", "7:29", "unknown name zzz"),
        (
            "text",
            "cs[0].c != cs[\"a\"].Red",
            "7:29",
            "incompatible types: Int and String",
        ),
        (
            "key",
            "cs[0].c != cs[0].Red[1]",
            "7:26",
            "indexing needs a map or a list; this value is Color",
        ),
    ];
    for (name, invariant, place, text) in cases {
        refused(
            &format!("shared-{name}"),
            indexed(any, invariant, ""),
            &format!("main.tal:{place}"),
            text,
        );
    }
    let cases = [
        ("absent", "cs[0].c != cs[7].Red", "ToolError"),
        (
            "sum",
            "all j in 0..0 { cs[j + 7].Red == cs.Red }",
            "ToolError",
        ),
        ("state", "cs[7].c != cs.Red", "ToolError"),
        ("present", "cs[0].c != cs[0].Red", "Counterexample"),
        ("bound", "all j in 0..1 { cs[j].Red == cs.Red }", "Holds"),
        ("none", "cs[0].c != cs.Red", "Counterexample"),
    ];
    for (name, invariant, expected) in cases {
        let files = indexed(any, invariant, "");
        assert_eq!(
            verdict(&format!("shared-{name}"), files),
            expected,
            "{name}"
        );
    }
}

#[test]
fn the_index_of_a_shared_member_is_checked_against_each_kind_of_set() {
    let enumerated = |invariant: &str| {
        let main = format!(
            "use cell

type Id {{
  A
  B
}}

inst cs[i in Id] = cell()

step {{ choose i in Id {{ cs[i].go }} }}

invariant p {{ {invariant} }}
"
        );
        vec![("main.tal", main), ("cell.tal", CELL.to_string())]
    };
    refused(
        "enum-int",
        enumerated("cs[A].c != cs[3].Green"),
        "main.tal:12:29",
        "incompatible types: Id and Int",
    );
    assert_eq!(
        verdict("enum-ok", enumerated("cs[A].c != cs[B].Green")),
        "Holds"
    );
    let parameter = |invariant: &str| {
        let main = format!(
            "use cell

param nodes: Set(Int)

inst cs[i in nodes] = cell()

step {{ choose i in nodes {{ cs[i].go }} }}

invariant p {{ {invariant} }}

scenario two {{
  nodes = {{1, 2}}
}}
"
        );
        vec![("main.tal", main), ("cell.tal", CELL.to_string())]
    };
    let name = "path-indices-param";
    let verdicts = |invariant: &str| {
        let files = parameter(invariant);
        run(name, &borrowed(&files), &["--engine", "native"])
    };
    assert_eq!(
        verdicts("all x in nodes { cs[x].c != cs[x].Green }")["p"],
        "Holds"
    );
    assert_eq!(
        verdicts("all x in nodes { cs[x].c != cs[x + 5].Green }")["p"],
        "ToolError"
    );
}
