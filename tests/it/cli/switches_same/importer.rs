use super::{parallel, run};
use serde_json::Value;

pub(super) const IMPORTER: &[&str] = &["tla-community-table", "tla-choose-points"];

const IMPORTER_MODELS: &[(&str, &str)] = &[
    ("CommSeq.tla", "CommSeq.cfg"),
    ("CommSeq.tla", "CommSeqPaths.cfg"),
    ("CommSeq.tla", "CommSeqMax.cfg"),
    ("CommSeq.tla", "CommSeqMin.cfg"),
    ("CommSeq.tla", "CommSeqCommon.cfg"),
    ("CommSeq.tla", "CommSeqFar.cfg"),
    ("CommSum.tla", "CommSum.cfg"),
    ("CommSum.tla", "CommSumStop.cfg"),
    ("FnChoose.tla", "FnChooseGood.cfg"),
    ("FnChoose.tla", "FnChooseBad.cfg"),
    ("FnChoose.tla", "FnChooseDiv.cfg"),
];

fn outcome(code: Option<i32>, report: &Value) -> Value {
    let jobs = report["jobs"]
        .as_array()
        .map(|jobs| {
            jobs.iter()
                .map(|job| serde_json::json!([job["property"], job["actual"], job["states"]]))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    serde_json::json!({ "exit": code, "jobs": jobs })
}

#[test]
fn an_importer_switch_changes_no_result() {
    let folder = "tests/fixtures/tla-input";
    let cases = IMPORTER_MODELS
        .iter()
        .flat_map(|model| IMPORTER.iter().map(move |switch| (*model, *switch)))
        .collect::<Vec<_>>();
    let wrong = parallel(&cases, |((tla, cfg), switch)| {
        let tla = format!("{folder}/{tla}");
        let cfg = format!("{folder}/{cfg}");
        let common = [
            "--cfg",
            cfg.as_str(),
            "--engine",
            "native",
            "--workers",
            "1",
        ];
        let (code, report) = run(&tla, &common);
        let default = outcome(code, &report);
        let mut with = common.to_vec();
        with.extend(["--disable-opt", switch]);
        let (code, report) = run(&tla, &with);
        let switched = outcome(code, &report);
        let jobs = default["jobs"].as_array().map_or(0, Vec::len);
        (switched != default || jobs == 0).then(|| {
            format!(
                "{tla} {cfg} --disable-opt {switch}:\n  default {default}\n  switch  {switched}"
            )
        })
    });
    let wrong = wrong.into_iter().flatten().collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
