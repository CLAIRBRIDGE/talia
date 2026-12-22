use super::forms15::{place, refused};
use super::*;

fn pinned_available(test: &str) -> bool {
    tlc_available(test)
        && !crate::support::skip_without(
            "the pinned 1.8 build of TLC (TALIA_TLC_PINNED)",
            std::env::var_os("TALIA_TLC_PINNED").is_some(),
            test,
        )
}

fn judge_with(spec: &str, workers: &str) -> serde_json::Value {
    let tla = fixture(&format!("tlcget/{spec}.tla"));
    let cfg = fixture(&format!("tlcget/{spec}.cfg"));
    let output = talia(&[
        "check",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--engine",
        "parity",
        "--json",
        "--workers",
        workers,
        "--timeout",
        "120",
    ]);
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{spec}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn rows(report: &serde_json::Value) -> Vec<(String, String, String, Option<u64>)> {
    report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            (
                row["job"].as_str().unwrap().to_string(),
                row["tlc"]["verdict"].as_str().unwrap().to_string(),
                row["native"]["verdict"].as_str().unwrap().to_string(),
                row["tlc"]["states"].as_u64(),
            )
        })
        .collect()
}

fn agrees(spec: &str, workers: &str, judge: &str, expected: &[(&str, &str, Option<u64>)]) {
    let report = judge_with(spec, workers);
    assert_eq!(report["judge"], judge, "{spec}: {report:#}");
    assert_eq!(report["equal"], true, "{spec}: {report:#}");
    let expected: Vec<(String, String, String, Option<u64>)> = expected
        .iter()
        .map(|(job, verdict, states)| {
            (
                job.to_string(),
                verdict.to_string(),
                verdict.to_string(),
                *states,
            )
        })
        .collect();
    assert_eq!(rows(&report), expected, "{spec}: {report:#}");
}

fn both_stop(spec: &str) {
    let report = judge_with(spec, "1");
    assert!(
        report["rows"]
            .as_array()
            .unwrap()
            .iter()
            .all(|row| { row["tlc"]["verdict"] == "error" && row["native"]["verdict"] == "error" }),
        "{spec}: {report:#}"
    );
}

fn import_stderr(spec: &str) -> String {
    let out = new_folder(&format!("tlcget-{spec}"));
    let tla = fixture(&format!("tlcget/{spec}.tla"));
    let cfg = fixture(&format!("tlcget/{spec}.cfg"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(output.status.success(), "{spec}: {output:?}");
    String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn tlc_settings_in_an_assume_are_judged_by_the_pinned_build() {
    let stderr = import_stderr("AssumeWorker");
    let at = |line: usize| format!("{}:{line}: ", fixture("tlcget/AssumeWorker.tla").display());
    assert!(
        stderr.contains(&format!(
            "warning: {}this ASSUME conjunct reads TLCGet(\"config\").mode, the search mode of TLC.\n  Talia's search is breadth-first: the value is \"bfs\" and the conjunct holds, so Talia dropped it.\n  TLC 1.7.4 stops here: it does not know TLCGet(\"config\"). The pinned TLC 1.8 build gives \"bfs\" for a breadth-first run.",
            at(6)
        )),
        "{stderr}"
    );
    assert!(
        stderr.contains(&format!(
            "warning: {}this ASSUME conjunct reads TLCGet(\"config\").worker, the number of TLC's workers.\n  Talia's result is the same with any number of workers, so Talia dropped the conjunct.\n  TLC stops here when it runs with more than one worker. TLC 1.7.4 always stops here: it does not know TLCGet(\"config\").",
            at(7)
        )),
        "{stderr}"
    );
    if !pinned_available("tlc_settings_in_an_assume_are_judged_by_the_pinned_build") {
        return;
    }
    let expected = [
        ("Small", "holds", Some(4)),
        ("Tiny", "violated", None),
        ("deadlock", "holds", Some(4)),
    ];
    agrees("AssumeMode", "1", "the pinned 1.8 build", &expected);
    agrees("AssumeWorker", "2", "the pinned 1.8 build", &expected);
    let report = judge_with("AssumeWorker", "2");
    let warnings = report["warnings"].as_array().unwrap();
    assert!(
        warnings
            .iter()
            .any(|warning| warning["kind"] == "tla_import"
                && warning["source"]["line"] == 7
                && warning["message"]
                    .as_str()
                    .unwrap()
                    .starts_with("this ASSUME conjunct reads TLCGet(\"config\").worker")),
        "{report:#}"
    );
    let report = judge_with("AssumeFalse", "1");
    assert_eq!(report["equal"], true, "{report:#}");
    assert!(
        report["rows"]
            .as_array()
            .unwrap()
            .iter()
            .all(|row| row["tlc"]["verdict"] == row["native"]["verdict"]),
        "{report:#}"
    );
}

#[test]
fn a_register_that_nothing_reads_is_dropped_and_its_value_evaluated() {
    let stderr = import_stderr("RegWrite");
    assert!(
        stderr.contains(&format!(
            "warning: {}:7: TLCSet(2, ...) writes TLC's register 2, and no part of the spec that Talia checks reads that register.\n  TLCSet is TRUE in TLC: Talia keeps the value TRUE, evaluates the written value, and drops the write.\n  TLCGet(2) is read only in Unused, which the cfg does not reach.",
            fixture("tlcget/RegWrite.tla").display()
        )),
        "{stderr}"
    );
    if !tlc_available("a_register_that_nothing_reads_is_dropped_and_its_value_evaluated") {
        return;
    }
    agrees(
        "RegWrite",
        "1",
        "TLC 1.7.4",
        &[
            ("Inv", "holds", Some(4)),
            ("Never", "violated", None),
            ("deadlock", "holds", Some(4)),
        ],
    );
    both_stop("RegStop");
}

#[test]
fn a_call_that_writes_a_file_is_dropped_as_a_line_of_an_action() {
    let stderr = import_stderr("CsvLine");
    assert!(
        stderr.contains(&format!(
            "warning: {}:10: CSVWrite writes a file in TLC; Talia does not write the file.\n  CSVWrite is TRUE in TLC and changes no state here (a line of an action): Talia keeps the value TRUE and evaluates its arguments.\n  When TLC cannot write the file, TLC stops; Talia goes on.",
            fixture("tlcget/CsvLine.tla").display()
        )),
        "{stderr}"
    );
    if !pinned_available("a_call_that_writes_a_file_is_dropped_as_a_line_of_an_action") {
        return;
    }
    agrees(
        "CsvLine",
        "1",
        "the pinned 1.8 build",
        &[("Small", "holds", Some(4)), ("deadlock", "deadlock", None)],
    );
    for spec in ["JsonLine", "NdJsonLine"] {
        agrees(
            spec,
            "1",
            "the pinned 1.8 build",
            &[
                ("Small", "holds", Some(3)),
                ("Tiny", "violated", None),
                ("deadlock", "holds", Some(3)),
            ],
        );
    }
    both_stop("CsvArgStop");
}

#[test]
fn the_other_forms_of_tlcget_tlcset_and_output_calls_are_refused() {
    let get = |key: &str| {
        match key {
        "config" => "TLCGet(\"config\") in this form: Talia admits only the ASSUME conjuncts TLCGet(\"config\").mode = \"bfs\" and TLCGet(\"config\").worker = 1; write the value of this setting of TLC in the spec".to_string(),
        _ => format!("TLCGet(\"{key}\"), a value of TLC's run that depends on the tool or changes during the search: Talia has no such value; write the value in the spec"),
    }
    };
    let write = |name: &str| {
        format!(
            "{name} writes a file in TLC, and here its value decides the result (an invariant, a property, an ASSUME, Init, a guard or a value; in TLC the file can be the only sign of a failure): Talia drops it only as a line of an action. Check the real invariant directly"
        )
    };
    let cases: Vec<(&str, &str, String)> = vec![
        ("ConfigInv", "9:14", get("config")),
        ("Level", "10:13", "TLCGet(\"level\"), the depth of the state in TLC's search: Talia does not give this value in an imported spec yet; write the depth as a variable of the spec".into()),
        ("RegRead", "12:11", "TLCGet(1) reads TLC's register 1, which TLC changes during its search: Talia has no such value; write the register as a variable of the spec".into()),
        ("Diameter", "13:16", get("diameter")),
        ("All", "14:11", "TLCGet(\"all\"), every register of TLC, which TLC changes during its search: Talia has no such value; write the registers as variables of the spec".into()),
        ("ExitNext", "15:36", "TLCSet(\"exit\", ...), a command that stops TLC's search (TLC then reports success): Talia has no such command; check the property directly".into()),
        ("ExitInv", "16:21", "TLCSet(\"exit\", ...), a command that stops TLC's search (TLC then reports success): Talia has no such command; check the property directly".into()),
        ("Pause", "17:37", "TLCSet(\"pause\", ...), a command to TLC: Talia has no such command".into()),
        ("VarKey", "18:38", "TLCSet with a register that is not an integer literal: Talia drops a register write only when it can show that nothing reads the register".into()),
        ("CsvInv", "19:20", write("CSVWrite")),
        ("JsonProp", "20:25", write("JsonSerialize")),
        ("CsvInit", "21:21", write("CSVWrite")),
        ("CsvGuard", "22:20", write("CSVWrite")),
        ("CsvAlt", "23:15", "CSVWrite as an alternative (\\/): its value TRUE decides the result; Talia drops a call that writes a file only as a line of an action. Check the real condition directly".into()),
        ("CsvForall", "24:57", write("CSVWrite")),
        ("PrintAlt", "25:25", "PrintT as an alternative (\\/) inside an invariant or a property: PrintT is TRUE, so in TLC the print is the only sign of a failure; check the real invariant directly".into()),
        ("Read", "26:17", "CSVRecords of the module CSV: the module exists only as Java code in TLC (census V3)".into()),
        ("SetCsv", "27:24", write("CSVWrite")),
        ("PrintDef", "29:25", "PrintT as an alternative (\\/) inside an invariant or a property: PrintT is TRUE, so in TLC the print is the only sign of a failure; check the real invariant directly".into()),
        ("PrintLet", "30:47", "PrintT as an alternative (\\/) inside an invariant or a property: PrintT is TRUE, so in TLC the print is the only sign of a failure; check the real invariant directly".into()),
    ];
    for (cfg, at, text) in &cases {
        refused(
            "tlcget/TlcRefuse",
            &format!("tlcget/TlcRefuse{cfg}.cfg"),
            &place("tlcget/TlcRefuse", at),
            text,
        );
    }
    let assumes: Vec<(&str, String)> = vec![
        ("ModeGenerate", get("config")),
        ("WorkerFour", get("config")),
        ("ConfigDepth", get("config")),
        ("DProp", "TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") reads the Java system property tlc2.tool.impl.Tool.cdot of TLC's run (TLC 1.7.4 does not know it): replace the call by the value that you give TLC with -Dtlc2.tool.impl.Tool.cdot=...".into()),
        ("CsvAssume", write("CSVWrite")),
    ];
    for (spec, text) in &assumes {
        let spec = format!("tlcget/Assume{spec}");
        refused(&spec, &format!("{spec}.cfg"), &place(&spec, "5:8"), text);
    }
    let others: Vec<(&str, &str, String)> = vec![
        ("TlcInst", "7:29", "T!TLCSet: an operator of the standard module TLC through a named INSTANCE (M!Op; census INST4)".into()),
        ("SeqInst", "7:19", "S!Len: an operator of the standard module Sequences through a named INSTANCE (M!Op; census INST4)".into()),
        ("OwnPrintCsv", "7:29", "CSVWrite in a spec with its own definition of PrintT: Talia writes a dropped call that writes a file with TLC's PrintT; rename the definition or remove the substitution".into()),
    ];
    for (spec, at, text) in &others {
        let spec = format!("tlcget/{spec}");
        refused(&spec, &format!("{spec}.cfg"), &place(&spec, at), text);
    }
    let out = new_folder("tlcget-SubstCsv");
    let (tla, cfg) = (
        fixture("tlcget/SubstCsv.tla"),
        fixture("tlcget/SubstCsv.cfg"),
    );
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains(&format!(
            "{}:1:10: not supported by talia import yet: CSVWrite in a spec with its own definition of PrintT",
            cfg.display()
        )),
        "{stderr}"
    );
}

#[test]
fn a_definition_with_the_name_of_a_tlc_operator_is_the_users() {
    for spec in ["OwnSet", "OwnGet", "OwnPrint", "OwnOut"] {
        let stderr = import_stderr(spec);
        let import_lines = crate::support::without_gate(&stderr);
        assert!(!import_lines.contains("warning:"), "{spec}: {stderr}");
    }
    let stderr = import_stderr("LocalInstSet");
    assert!(
        stderr.contains("TLCSet(1, ...) writes TLC's register 1"),
        "{stderr}"
    );
    if !tlc_available("a_definition_with_the_name_of_a_tlc_operator_is_the_users") {
        return;
    }
    for spec in ["OwnSet", "OwnGet", "OwnPrint", "OwnOut", "LocalInstSet"] {
        agrees(
            spec,
            "1",
            "TLC 1.7.4",
            &[("Inv", "violated", None), ("deadlock", "holds", Some(3))],
        );
    }
    agrees(
        "ExtendsUnused",
        "1",
        "TLC 1.7.4",
        &[("Small", "holds", Some(3)), ("deadlock", "holds", Some(3))],
    );
}
