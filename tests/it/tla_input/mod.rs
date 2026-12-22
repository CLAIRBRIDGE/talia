use std::path::{Path, PathBuf};
use std::process::{Command, Output};

mod annot;
mod community;
mod corpus;
mod fair_arg;
mod fair_group;
mod fair_guard;
mod intern_order;
mod judge_store;
mod judges;
mod nesting;
mod opt_flow;
mod prop_fair;
mod stop_proof;
mod subact;
mod symtriv;
mod tool_tlc;
mod trace_replay;
mod unset_path;

const FIXTURES: &str = "tests/fixtures/tla-input";

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(FIXTURES)
        .join(name)
}

fn talia(args: &[&str]) -> Output {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(crate::support::tla_args(args))
        .output()
        .unwrap();
    crate::support::remove_kept_import(&output.stderr);
    output
}

fn new_folder(label: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "talia-it-tla-{label}-{}-{}",
        std::process::id(),
        crate::support::test_name()
    ));
    let _ = std::fs::remove_dir_all(&path);
    path
}

fn assert_refused(spec: &str, place: &str, construct: &str) {
    let out = new_folder(spec);
    let tla = fixture(&format!("{spec}.tla"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    let expected = format!("{place}: not supported by talia import yet: {construct}");
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}

#[test]
fn choose_over_strings_that_the_spec_writes_is_the_one_element() {
    let text = imported_text("RefuseChoose");
    assert!(
        text.contains("if w.size > 1 {")
            && text.contains(
                "RefuseChoose.tla:4:13: two or more elements meet the condition of this CHOOSE"
            ),
        "{text}"
    );
}

#[test]
fn enabled_of_an_unnamed_action_is_refused() {
    assert_refused(
        "RefuseEnabled",
        &format!("{}:6:12", fixture("RefuseEnabled.tla").display()),
        "ENABLED of an action expression that is not a named action (census TMP11)",
    );
}

fn imported_text(spec: &str) -> String {
    let out = new_folder(spec);
    let tla = fixture(&format!("{spec}.tla"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    text
}

#[test]
fn places_where_tlc_stops_import_as_the_built_in_unreachable() {
    let act = imported_text("CaseAct");
    assert!(
        act.contains("require unreachable(\"CaseAct.tla:8:")
            && act.contains("no arm of this CASE holds\")"),
        "{act}"
    );
    let expr = imported_text("CaseExpr");
    assert!(expr.contains("unreachable(\"CaseExpr.tla:7:"), "{expr}");
    let read = imported_text("FieldRead");
    assert!(
        read.contains(".record_shape in {\"adr,op,val\"}")
            && read.contains("unreachable(\"FieldRead.tla:10:29: the record has no field val\")")
            && read.contains("} else { req }"),
        "{read}"
    );
}

#[test]
fn a_recursive_call_that_does_not_shrink_a_parameter_is_refused() {
    assert_refused(
        "RefuseShrink",
        &format!("{}:5:37", fixture("RefuseShrink.tla").display()),
        "a recursive call that does not visibly shrink a parameter (Talia needs p - k, Tail(p) or p \\ {CHOOSE x \\in p : ...}; census OP5); give the measure in a comment \\* @talia: decreases m above the definition",
    );
}

#[test]
fn a_recursive_function_call_that_does_not_shrink_is_refused() {
    assert_refused(
        "RefuseRecFun",
        &format!("{}:8:65", fixture("RefuseRecFun.tla").display()),
        "a recursive call that does not visibly shrink a parameter (Talia needs p - k, Tail(p), or p \\ {x} with x bound in p or chosen from p by CHOOSE; census OP6, OP8)",
    );
}

#[test]
fn import_writes_one_tal_file_into_a_new_folder() {
    let out = new_folder("counter");
    let tla = fixture("Counter.tla");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = std::fs::read_to_string(out.join("Counter.tal")).unwrap();
    for line in [
        "param n: Int",
        "state x: Int",
        "fair next_",
        "invariant in_range",
        "temporal back",
    ] {
        assert!(text.contains(line), "{line:?} not in\n{text}");
    }
    let again = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert_eq!(again.status.code(), Some(2));
    std::fs::remove_dir_all(&out).unwrap();
}

#[test]
fn check_takes_a_tla_entry() {
    let tla = fixture("Jugs.tla");
    let output = talia(&["check", tla.to_str().unwrap(), "--json", "--workers", "1"]);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    let actual = |property: &str| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .map(|job| job["actual"].as_str().unwrap().to_string())
    };
    assert_eq!(actual("type_ok").as_deref(), Some("Holds"), "{report:#}");
    assert_eq!(
        actual("not_solved").as_deref(),
        Some("Counterexample"),
        "{report:#}"
    );
    let names = report["tla_names"].as_array().expect("tla_names");
    let not_solved = names
        .iter()
        .find(|name| name["talia"] == "not_solved")
        .unwrap_or_else(|| panic!("{report:#}"));
    assert_eq!(not_solved["tla"], "NotSolved");
    assert_eq!(not_solved["line"], 24);
    assert_eq!(not_solved["file"], tla.to_str().unwrap());
}

#[test]
fn check_of_a_tla_entry_names_the_tla_lines_of_a_counterexample() {
    let tla = fixture("Jugs.tla");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", tla.to_str().unwrap(), "--workers", "1"])
        .args(crate::support::tla_flag(&tla))
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stdout}{stderr}");
    assert!(!stderr.contains("leftover"), "{stderr}");
    let file = tla.display();
    let words: Vec<String> = stdout
        .lines()
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    for line in [
        "Jugs.tal is the import of the .tla file; its names are, in TLA+:".to_string(),
        format!("init Init at {file}:7:1"),
        format!("fill_big FillBig at {file}:9:1"),
        format!("not_solved NotSolved at {file}:24:1"),
    ] {
        assert!(words.contains(&line), "{line:?} not in\n{stdout}");
    }
    let kept = stderr
        .lines()
        .find_map(|line| line.strip_prefix("note: the import stays at "))
        .and_then(|rest| rest.split("; ").next())
        .unwrap_or_else(|| panic!("no kept import in\n{stderr}"));
    let kept = Path::new(kept);
    assert!(kept.is_file(), "{stderr}");
    assert_eq!(kept.file_name().unwrap(), "Jugs.tal");
    assert!(stdout.contains("Jugs.tal:77"), "{stdout}");
    std::fs::remove_dir_all(kept.parent().unwrap()).unwrap();
}

#[test]
fn import_without_out_writes_the_tal_file_in_the_current_folder() {
    let folder = new_folder("cwd");
    std::fs::create_dir_all(&folder).unwrap();
    let tla = fixture("Counter.tla");
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["import", tla.to_str().unwrap()])
            .args(crate::support::tla_flag(&tla))
            .current_dir(&folder)
            .output()
            .unwrap()
    };
    let first = run();
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    assert!(folder.join("Counter.tal").is_file());
    let again = run();
    assert_eq!(again.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&again.stderr).contains("Counter.tal exists"));
    std::fs::remove_dir_all(&folder).unwrap();
}

#[test]
fn import_of_print_says_once_that_the_text_is_not_printed() {
    let out = new_folder("print");
    let tla = fixture("PrimeArg.tla");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    let note = "Print and PrintT keep their value; the import does not print their text";
    assert_eq!(stderr.matches(note).count(), 1, "{stderr}");
    assert!(
        stderr.contains(&format!("note: {}:13:", tla.display())),
        "{stderr}"
    );
    std::fs::remove_dir_all(&out).unwrap();
}

#[test]
fn import_reads_later_modules_of_the_same_file() {
    let out = new_folder("later");
    let tla = fixture("LaterMods.tla");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = std::fs::read_to_string(out.join("LaterMods.tal")).unwrap();
    for line in ["const limit", "h_inc"] {
        assert!(text.contains(line), "{line:?} not in\n{text}");
    }
    std::fs::remove_dir_all(&out).unwrap();
}

#[test]
fn a_tla_name_that_is_a_talia_word_is_renamed() {
    let out = new_folder("reserved");
    let tla = fixture("ReservedName.tla");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = std::fs::read_to_string(out.join("ReservedName.tal")).unwrap();
    assert!(text.contains("unreachable_"), "{text}");
    assert_eq!(
        text.matches("unreachable").count(),
        text.matches("unreachable_").count(),
        "{text}"
    );
    std::fs::remove_dir_all(&out).unwrap();
}

#[test]
fn a_function_compared_with_a_record_is_refused() {
    let out = new_folder("fn-compare");
    let tla = fixture("RefuseFnCompare.tla");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains("RefuseFnCompare.tla:8:")
            && stderr.contains("Talia cannot compare a tuple, or a record, with a function; both sides must be the same kind"),
        "{stderr}"
    );
}

#[test]
fn an_option_value_imports_with_none_and_some_and_a_payload_read_is_refused() {
    let text = imported_text("OptVal");
    for line in [
        "state last: Option(Int)",
        "last = None",
        "last' = Some(n)",
        "last == None",
        "last != Some(2)",
    ] {
        assert!(text.contains(line), "{line:?} not in\n{text}");
    }
    assert!(text.contains("in {Some("), "{text}");
    let read = imported_text("OptRead");
    assert!(
        read.contains("if last != None { last ?? 0 } else { unreachable(\"OptRead.tla:14:24: the none value is read as an integer\") }"),
        "{read}"
    );
    let tla = fixture("RefuseOptRead.tla");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        new_folder("refuseopt").to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains(&format!("{}:12:", tla.display()))
            && stderr.contains("a read of a value of a declared Option type as an integer: the import writes the checked unwrap only where an operator reads the value as an integer, a set, a function or a record"),
        "{stderr}"
    );
}

#[test]
fn an_argument_of_a_recursive_operator_that_can_stop_is_refused() {
    assert_refused(
        "RefuseArgStop",
        &format!("{}:11:14", fixture("RefuseArgStop.tla").display()),
        "an argument of a recursive operator that can reach a place where TLC stops",
    );
}

#[test]
fn rule_tr1_reads_an_option_from_the_type_invariant_and_prints_it() {
    let tla = fixture("Tr1.tla");
    let out = new_folder("tr1");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    for expected in [
        "last has the type Option(Int), with NoVal as None (rule TR1, from the type invariant TypeOK)",
        "slot has the type Map(Int, Option(Int)), with NoVal as None (rule TR1",
    ] {
        assert!(stderr.contains(expected), "{expected:?} in {stderr}");
    }
    let text = std::fs::read_to_string(out.join("Tr1.tal")).unwrap();
    assert!(text.contains("last: Option(Int)"), "{text}");
    let _ = std::fs::remove_dir_all(&out);
}
