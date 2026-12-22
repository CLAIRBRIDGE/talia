use super::*;

const MAPPED: &str = "tests/it/modules/mapped_assert_jobs/models/expect_counterexample/main.tal";
const PLAIN: &str = "tests/fixtures/certificate/counter.tal";

fn job_mut<'a>(report: &'a mut Value, property: &str) -> &'a mut Value {
    report["jobs"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|job| job["property"] == property)
        .unwrap()
}

fn last_step(job: &mut Value) -> &mut Value {
    job["trace"]["steps"]
        .as_array_mut()
        .unwrap()
        .last_mut()
        .unwrap()
}

fn changed(report: &Value, edit: impl Fn(&mut Value)) -> Vec<u8> {
    let mut report = report.clone();
    edit(&mut report);
    report.to_string().into_bytes()
}

fn answer(bin: &Path, entry: &str, path: &Path, job: &str) -> String {
    let ran = run_trace_check(bin, Path::new(entry), path);
    match trace_lines(&ran) {
        Ok(lines) => lines
            .iter()
            .find(|line| line.job == job)
            .map_or_else(|| format!("no line for {job}"), |line| line.answer.clone()),
        Err(why) => why,
    }
}

#[test]
fn the_reader_takes_fits_only_on_a_mapped_assert_counterexample() {
    let Some(bin) = reference_for("the_reader_takes_fits_only_on_a_mapped_assert_counterexample")
    else {
        return;
    };
    let folder = out_folder("reader_fits");
    let mapped = talia_report(Path::new(MAPPED)).unwrap();
    let plain = talia_report(Path::new(PLAIN)).unwrap();
    let mut probe = mapped.clone();
    assert!(
        last_step(job_mut(&mut probe, "c.not_two"))["fits"].is_string(),
        "the report of {MAPPED} has no fits on the last step: {mapped}"
    );
    let witness = changed(&mapped, |report| {
        job_mut(report, "c.not_two")["actual"] = "Witness".into();
    });
    let witness_no_fits = changed(&mapped, |report| {
        let job = job_mut(report, "c.not_two");
        job["actual"] = "Witness".into();
        last_step(job).as_object_mut().unwrap().remove("fits");
    });
    let forged = changed(&plain, |report| {
        last_step(job_mut(report, "small"))["fits"] = "c.go(7)".into();
    });
    let cases: Vec<(&str, &str, Vec<u8>, &str, &str)> = vec![
        (
            "mapped",
            MAPPED,
            mapped.to_string().into_bytes(),
            "c.not_two",
            "out(job: an assert of an instance with maps is not in the reference)",
        ),
        (
            "mapped-witness",
            MAPPED,
            witness,
            "c.not_two",
            "rejected(the trace of c.not_two has the field fits and claims Witness; only the counterexample of an assert of an instance with maps has it)",
        ),
        (
            "mapped-witness-no-fits",
            MAPPED,
            witness_no_fits,
            "c.not_two",
            "rejected(the job c.not_two is an assert, and the trace claims Witness)",
        ),
        (
            "plain-forged-fits",
            PLAIN,
            forged,
            "small",
            "rejected(the trace of small has the field fits, and small is no assert of an instance with maps)",
        ),
    ];
    let mut failures = Vec::new();
    for (case, entry, bytes, job, wanted) in cases {
        let path = folder.join(format!("{case}.json"));
        std::fs::write(&path, &bytes).unwrap();
        let got = answer(&bin, entry, &path, job);
        eprintln!("{case}: {got}");
        if got != wanted {
            failures.push(format!("{case}: wanted {wanted}, got {got}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
