use serde_json::{Map, Value};

pub(super) fn retain_coverage(job: &mut Map<String, Value>) {
    if let Some(replay) = job.get_mut("replay").and_then(Value::as_object_mut) {
        replay.retain(|key, _| {
            matches!(
                key.as_str(),
                "path" | "property" | "fairness" | "checked" | "not_checked"
            )
        });
    }
}

pub(super) fn parallel_coverage(job: &mut Map<String, Value>) {
    retain_coverage(job);
    if let Some(parts) = job.get_mut("index_results").and_then(Value::as_array_mut) {
        for part in parts {
            let part = part.as_object_mut().unwrap();
            parallel_coverage(part);
            part.retain(|key, _| matches!(key.as_str(), "replay" | "index_results"));
        }
    }
}

pub(super) fn without_lasso(result: &Value) -> Value {
    let mut result = result.clone();
    for job in result["jobs"].as_array_mut().unwrap() {
        if job
            .get("trace")
            .and_then(|trace| trace.get("end"))
            .is_some_and(|end| !end.is_null())
        {
            let job = job.as_object_mut().unwrap();
            retain_coverage(job);
            job.remove("trace");
            job.remove("diagnosis");
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn replay_comparison_keeps_coverage_and_tracks_trace_exclusions() {
        let report = json!({ "jobs": [{
            "property": "p", "actual": "Counterexample", "matched": true,
            "trace": { "end": { "Loop": { "step": 0 } } },
            "replay": { "checked": true, "steps": 2, "path": true,
                "property": true, "fairness": true, "not_checked": null }
        }] });
        let mut longer = report.clone();
        longer["jobs"][0]["replay"]["steps"] = json!(9);
        for exact in [false, true] {
            let base = crate::cli::switches_same::results(Some(0), &report, exact);
            let changed = crate::cli::switches_same::results(Some(0), &longer, exact);
            if exact {
                assert_ne!(base, changed);
            }
            assert_eq!(without_lasso(&base), without_lasso(&changed));
            for key in ["checked", "path", "property", "fairness", "not_checked"] {
                let mut changed = changed.clone();
                changed["jobs"][0]["replay"][key] = json!("different coverage");
                assert_ne!(without_lasso(&base), without_lasso(&changed), "{key}");
            }
        }
        let mut finite = report.clone();
        finite["jobs"][0]["trace"]
            .as_object_mut()
            .unwrap()
            .remove("end");
        let base = crate::cli::switches_same::results(Some(0), &finite, true);
        finite["jobs"][0]["replay"]["steps"] = json!(9);
        let changed = crate::cli::switches_same::results(Some(0), &finite, true);
        assert_ne!(without_lasso(&base), without_lasso(&changed));
        let mut indexed = report.clone();
        indexed["jobs"][0]["index_results"] = json!([{
            "replay": report["jobs"][0]["replay"]
        }]);
        let base = crate::cli::switches_same::results(Some(0), &indexed, false);
        indexed["jobs"][0]["index_results"][0]["replay"]["steps"] = json!(9);
        assert_eq!(
            base,
            crate::cli::switches_same::results(Some(0), &indexed, false)
        );
        indexed["jobs"][0]["index_results"][0]["replay"]["fairness"] = json!(false);
        assert_ne!(
            base,
            crate::cli::switches_same::results(Some(0), &indexed, false)
        );
    }
}
