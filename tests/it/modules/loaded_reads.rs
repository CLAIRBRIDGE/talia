use super::temporal_reads::{run, talia};
use std::collections::BTreeMap;

const ENTRY: &str = "use mid

inst a = mid()

step { a.go }

spec main { allow Deadlock }
";

const COUNTER: &str = "use lib *

pub state t: Tag

init { t = Mark(k: 0) }

pub action go {
  require t.k < 2
  next { t' = Mark(k: t.k + 1) }
}

pub invariant small { t.k <= 1 }
";

const SET: &str = "use lib *

pub state t: Tag

init { t = Mark(k: set.empty()) }

pub action go {
  require set.size(t.k) < 2
  next { t' = Mark(k: t.k union {set.size(t.k)}) }
}

pub invariant small { set.size(t.k) <= 1 }
";

const MAP_KEY: &str = "use lib *

pub state t: Tag

state c: Int

init {
  t = Mark(k: {0: True})
  c = 0
}

pub action go {
  require c < 2
  next {
    t' = Mark(k: {c + 1: True})
    c' = c + 1
  }
}

pub invariant small { c <= 1 }
";

const MESSAGE: &str = "use lib *

pub state t: Tag

init { t = Mark(k: 0) }

fn val(v: Tag) -> Int {
  case v {
    Mark(k: k) -> k
    Other      -> 9
  }
}

pub action go {
  require val(t) < 2
  next { t' = Mark(k: val(t) + 1) }
}

pub invariant small { val(t) <= 1 }
";

const FN_ENTRY: &str = "use mid { twice }

inst a = mid()

step { a.go }

invariant far { twice(a.n) <= 4 }

invariant near { twice(a.n) <= 3 }

spec main { allow Deadlock }
";

const FN_MID: &str = "use lib *

fn twice(x: Int) -> Int {
  clamp(x) + clamp(x)
}

pub state n: Int

init { n = 0 }

pub action go {
  require n < 2
  next { n' = n + 1 }
}

pub invariant small { n <= 1 }
";

fn report(name: &str, files: &[(&str, &str)]) -> (String, BTreeMap<String, String>) {
    let output = talia(name, files, &["--timeout", "120"]);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!text.contains("unknown name"), "{name}: {text}");
    let second = text.lines().nth(1).unwrap_or_default().to_string();
    (second, run(name, files, &["--engine", "native"]))
}

const TYPES: [(&str, &str, &str); 7] = [
    (
        "record-field",
        "const lim = 2\n\ntype Tag {\n  Mark(k: 0..lim)\n}\n",
        COUNTER,
    ),
    (
        "message-field",
        "const lim = 2\n\ntype Tag {\n  Mark(k: 0..lim)\n  Other\n}\n",
        MESSAGE,
    ),
    (
        "set-argument",
        "const lim = 2\n\ntype Tag {\n  Mark(k: Set(0..lim))\n}\n",
        SET,
    ),
    (
        "map-key",
        "const lim = 2\n\ntype Tag {\n  Mark(k: Map(0..lim, Bool))\n}\n",
        MAP_KEY,
    ),
    (
        "fn-in-bound",
        "const lim = 2\n\nfn top() -> Int {\n  lim\n}\n\ntype Tag {\n  Mark(k: 0..top())\n}\n",
        COUNTER,
    ),
    (
        "const-of-const",
        "const base = 1\n\nconst lim = base + 1\n\ntype Tag {\n  Mark(k: 0..lim)\n}\n",
        COUNTER,
    ),
    (
        "const-annotation",
        "const lim = 2\n\nconst top: 0..lim = 2\n\ntype Tag {\n  Mark(k: 0..top)\n}\n",
        COUNTER,
    ),
];

#[test]
fn a_type_of_a_loaded_file_reads_a_const_in_a_range() {
    let mut wrong = Vec::new();
    for (form, lib, mid) in TYPES {
        let files = [("main.tal", ENTRY), ("mid.tal", mid), ("lib.tal", lib)];
        let (states, jobs) = report(&format!("loaded-reads-{form}"), &files);
        if !states.ends_with("spec main: 3 states, 2 transitions (native)")
            || jobs != BTreeMap::from([("a.small".to_string(), "Counterexample".to_string())])
        {
            wrong.push(format!("{form}: {states}: {jobs:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const FNS: [(&str, &str); 7] = [
    (
        "parameter",
        "const lim = 2\n\nfn clamp(v: 0..lim) -> Int {\n  v\n}\n",
    ),
    (
        "result",
        "const lim = 2\n\nfn clamp(v: Int) -> 0..lim {\n  v\n}\n",
    ),
    (
        "fn-value",
        "const lim = 2\n\nfn app(f: fn(Int) -> Int, v: Int) -> Int {\n  f(v)\n}\n\nfn clamp(v: Int) -> Int {\n  app(fn(w: 0..lim) -> 0..lim { w }, v)\n}\n",
    ),
    (
        "const-annotation",
        "const lim = 2\n\nconst zero: 0..lim = 0\n\nfn clamp(v: Int) -> Int {\n  v + zero\n}\n",
    ),
    (
        "set-parameter",
        "const lim = 2\n\nfn pick(s: Set(0..lim), v: Int) -> Int {\n  if v in s { v } else { 0 }\n}\n\nfn clamp(v: Int) -> Int {\n  pick({0, 1, 2}, v)\n}\n",
    ),
    (
        "requires",
        "const lim = 2\n\nfn clamp(v: Int) -> Int\n  requires v <= lim\n{\n  v\n}\n",
    ),
    (
        "body",
        "const lim = 2\n\nfn clamp(v: Int) -> Int {\n  min(v, lim)\n}\n",
    ),
];

#[test]
fn a_fn_of_a_loaded_file_reads_a_const_in_a_type() {
    let want = BTreeMap::from(
        [
            ("far", "Holds"),
            ("near", "Counterexample"),
            ("a.small", "Counterexample"),
        ]
        .map(|(name, verdict)| (name.to_string(), verdict.to_string())),
    );
    let mut wrong = Vec::new();
    for (form, lib) in FNS {
        let files = [
            ("main.tal", FN_ENTRY),
            ("mid.tal", FN_MID),
            ("lib.tal", lib),
        ];
        let (states, jobs) = report(&format!("loaded-reads-fn-{form}"), &files);
        if !states.ends_with("spec main: 3 states, 2 transitions (native)") || jobs != want {
            wrong.push(format!("{form}: {states}: {jobs:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_range_of_a_shared_type_has_the_value_of_the_const() {
    let files = [
        ("main.tal", ENTRY),
        ("mid.tal", COUNTER),
        (
            "lib.tal",
            "const lim = 1\n\ntype Tag {\n  Mark(k: 0..lim)\n}\n",
        ),
    ];
    let output = talia("loaded-reads-value", &files, &["--timeout", "120"]);
    let text = String::from_utf8_lossy(&output.stdout).to_string();
    assert!(text.starts_with("at most 2 states\n"), "{text}");
    assert!(text.contains("k is outside its declared range"), "{text}");
}
