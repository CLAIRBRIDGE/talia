use super::temporal_reads::{error, run, talia};
use std::collections::BTreeMap;

const CELL: &str = "pub state n: Int

init { n = 0 }

pub action go {
  require n == 0
  next { n' = 1 }
}

step {
  choose {
    go
    next {}
  }
}

spec main {}
";

const STATE_X: &str = "state x: Int

init { x = 0 }

action up {
  require x == 0
  next { x' = 1 }
}
";

const STEP: &str = "step {
  choose {
    up
    next {}
  }
}
";

fn entry(uses: &str, declarations: &str, instance: &str, properties: &str, spec: &str) -> String {
    let properties = if properties.is_empty() {
        String::new()
    } else {
        format!("{properties}\n\n")
    };
    format!("{uses}\n\n{declarations}\n{instance}\n\n{STEP}\n{properties}{spec}\n")
}

fn jobs(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(name, verdict)| (name.to_string(), verdict.to_string()))
        .collect()
}

fn refusal(mapping: &str) -> String {
    format!(
        "cannot decide enabled cs.go: the mapping {mapping} does not reach each next value of n (Talia cannot prove that it does); write n = <a state> or remove the read"
    )
}

#[test]
fn an_index_named_like_a_state_is_the_index_in_a_mapping() {
    for (binder, properties) in [
        ("x", "invariant can { enabled cs[0].go }"),
        ("i", "invariant can { enabled cs[0].go }"),
        ("x", "invariant never { !(enabled cs[0].go) }"),
        ("i", "invariant never { !(enabled cs[0].go) }"),
    ] {
        let instance = format!("inst cs[{binder} in 0..1] = cell() maps {{ n = {binder} }}");
        let model = entry("use cell", STATE_X, &instance, properties, "spec main {}");
        let name = format!("index-state-{binder}-{}", properties.len());
        let text = error(&name, &[("main.tal", model.as_str()), ("cell.tal", CELL)]);
        assert!(
            text.contains(&refusal(&format!("n = {binder}"))),
            "{name}: {text}"
        );
    }
}

#[test]
fn an_index_named_like_a_state_is_read_as_the_index() {
    for binder in ["x", "i"] {
        let instance = format!("inst cs[{binder} in 0..1] = cell() maps {{ n = {binder} }}");
        let properties = "invariant ia { cs[1].n == 1 }\n\ninvariant ib { cs[0].n == 0 }";
        let model = entry("use cell", STATE_X, &instance, properties, "spec main {}");
        assert_eq!(
            run(
                &format!("index-read-{binder}"),
                &[("main.tal", model.as_str()), ("cell.tal", CELL)],
                &["--engine", "native"]
            ),
            jobs(&[("ia", "Holds"), ("ib", "Holds")]),
            "{binder}"
        );
    }
}

#[test]
fn a_fairness_counterexample_with_an_index_named_like_a_state_is_not_decided() {
    let cell = CELL
        .replace("init { n = 0 }", "init { choose v in 0..1 { n = v } }")
        .replace("spec main {}", "spec main { fair go }");
    for binder in ["x", "i"] {
        let instance = format!("inst cs[{binder} in 0..1] = cell() maps {{ n = {binder} }}");
        let model = entry(
            "use cell",
            STATE_X,
            &instance,
            "",
            "spec main { refines cs }",
        );
        let name = format!("index-fair-{binder}");
        let output = talia(
            &name,
            &[("main.tal", model.as_str()), ("cell.tal", cell.as_str())],
            &["--engine", "native", "--json", "--timeout", "120"],
        );
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|error| panic!("{name}: {error}: {output:?}"));
        let job = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "cs.fairness")
            .unwrap_or_else(|| panic!("{name}: {report:#}"));
        assert_eq!(job["actual"], "NotChecked", "{name}: {job:#}");
        assert_eq!(
            job["error"],
            format!(
                "not decided: the trace is a Counterexample by the guard of the fair action, and it can be false: the mapping n = {binder} does not reach each next value of n (Talia cannot prove that it does); write n = <a state>"
            ),
            "{name}: {job:#}"
        );
    }
}

#[test]
fn a_state_with_no_mapping_line_and_an_index_of_its_name() {
    let state_n = "state n: Int

init { n = 0 }

action up {
  require n == 0
  next { n' = 1 }
}
";
    let properties = "invariant can { enabled cs[0].go }";
    let model = |binder: &str| {
        entry(
            "use cell",
            state_n,
            &format!("inst cs[{binder} in 0..1] = cell() maps {{ }}"),
            properties,
            "spec main {}",
        )
    };
    let text = error(
        "index-implicit-n",
        &[("main.tal", model("n").as_str()), ("cell.tal", CELL)],
    );
    assert!(text.contains(&refusal("n = n")), "{text}");
    assert_eq!(
        run(
            "index-implicit-i",
            &[("main.tal", model("i").as_str()), ("cell.tal", CELL)],
            &["--engine", "native"]
        ),
        jobs(&[("can", "Counterexample")])
    );
}

#[test]
fn an_index_named_like_a_state_is_a_fixed_key() {
    let declarations = "state x: Int

state arr[0..1]: Int

init {
  x   = 0
  arr = {k in 0..1 |-> 0}
}

action up {
  require x == 0
  next { x' = 1 }
}
";
    let properties = "invariant can { enabled cs[0].go }";
    for binder in ["x", "i"] {
        let instance = format!("inst cs[{binder} in 0..1] = cell() maps {{ n = arr[{binder}] }}");
        let model = entry(
            "use cell",
            declarations,
            &instance,
            properties,
            "spec main {}",
        );
        assert_eq!(
            run(
                &format!("index-key-{binder}"),
                &[("main.tal", model.as_str()), ("cell.tal", CELL)],
                &["--engine", "native"]
            ),
            jobs(&[("can", "Holds")]),
            "{binder}"
        );
    }
    let model = entry(
        "use cell",
        declarations,
        "inst cs[i in 0..1] = cell() maps { n = arr[x] }",
        properties,
        "spec main {}",
    );
    let text = error(
        "index-key-state",
        &[("main.tal", model.as_str()), ("cell.tal", CELL)],
    );
    assert!(text.contains(&refusal("n = arr[x]")), "{text}");
}

const KEYED: &str = "param lim: Int

pub state v[0..lim]: Int

init { v = {k in 0..lim |-> 0} }

pub action go {
  require v[0] == 0
  next { v'[0] = 1 }
}

step {
  choose {
    go
    next {}
  }
}

spec main {}
";

#[test]
fn keys_that_read_the_index_are_not_the_keys_of_a_state_of_the_file() {
    let declarations = "const x = 1

state z: Int

state arr[0..x]: Int

init {
  z   = 0
  arr = {k in 0..x |-> 0}
}

action up {
  require z == 0
  next { z' = 1 }
}
";
    for binder in ["x", "i"] {
        let instance =
            format!("inst cs[{binder} in 0..1] = cell(lim = {binder}) maps {{ v = arr }}");
        let model = entry(
            "use cell",
            declarations,
            &instance,
            "invariant can { enabled cs[0].go }",
            "spec main {}",
        );
        let name = format!("index-keys-{binder}");
        let text = error(&name, &[("main.tal", model.as_str()), ("cell.tal", KEYED)]);
        assert!(
            text.contains("cannot decide enabled cs.go: the mapping v = arr does not reach each next value of v: arr has one value for each key of 0 .. x (Talia cannot prove that v has the same keys)"),
            "{name}: {text}"
        );
    }
}

const LIMITED: &str = "param lim: Int

pub state n: Int

init { n = 0 }

pub action go {
  require n < lim
  next { n' = n + 1 }
}

step {
  choose {
    go
    next {}
  }
}

spec main {}
";

const STATES_XY: &str = "state x: Int

state y: Int

init {
  x = 0
  y = 0
}

action up {
  require x == 0
  next { x' = 1 }
}
";

#[test]
fn an_argument_reads_an_index_named_like_a_state() {
    let properties = "invariant ok { cs[0].n == 0 }";
    for (form, maps) in [("mapped", " maps { n = y }"), ("plain", "")] {
        for binder in ["x", "i"] {
            let instance = format!("inst cs[{binder} in 0..1] = cell(lim = {binder}){maps}");
            let model = entry("use cell", STATES_XY, &instance, properties, "spec main {}");
            let name = format!("index-argument-{form}-{binder}");
            assert_eq!(
                run(
                    &name,
                    &[("main.tal", model.as_str()), ("cell.tal", LIMITED)],
                    &["--engine", "native"]
                ),
                jobs(&[("ok", "Holds")]),
                "{name}"
            );
        }
        let instance = format!("inst cs[x in 0..1] = cell(lim = y){maps}");
        let model = entry("use cell", STATES_XY, &instance, properties, "spec main {}");
        let name = format!("index-argument-{form}-state");
        let text = error(
            &name,
            &[("main.tal", model.as_str()), ("cell.tal", LIMITED)],
        );
        assert!(
            text.contains("instance arguments must be constant expressions; y is state"),
            "{name}: {text}"
        );
    }
}

#[test]
fn the_index_set_reads_a_const_with_the_name_of_the_index() {
    let entry = "use own

const k = 0

step { own.up }

invariant m { k == 0 }

spec main { allow Deadlock }
";
    for binder in ["k", "i"] {
        let own = format!(
            "use cell

const k = 1

pub state y: Int

init {{ y = 0 }}

pub action up {{
  require y == 0
  next {{ y' = 1 }}
}}

inst cs[{binder} in 0..k] = cell()

pub invariant two {{ cs[1].n == 0 }}
"
        );
        assert_eq!(
            run(
                &format!("index-set-{binder}"),
                &[
                    ("main.tal", entry),
                    ("own.tal", own.as_str()),
                    ("cell.tal", CELL)
                ],
                &["--engine", "native"]
            ),
            jobs(&[("two", "Holds"), ("m", "Holds")]),
            "{binder}"
        );
    }
}
