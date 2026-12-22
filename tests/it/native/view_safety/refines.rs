use super::*;

const FOLDER: &str = "tests/fixtures/view-safety/refines";

pub(super) const SAFE: [&str; 3] = ["safe_fair", "safe_write", "safe_indexed"];

const UNSAFE: [&str; 4] = [
    "unsafe_mapping",
    "unsafe_enabled",
    "unsafe_fair_refined",
    "unsafe_indexed",
];

pub(super) fn file(name: &str) -> String {
    format!("{FOLDER}/{name}.tal")
}

#[test]
fn refines_views_proved_safe_keep_the_verdicts_of_the_model() {
    let (mut jobs, mut states) = (0, 0);
    for name in SAFE {
        let file = file(name);
        let checked = load(&file, None).unwrap_or_else(|error| panic!("{file}: {error}"));
        let view = spec_view(&checked, "main");
        assert!(view.proved_safe(), "{file}: {view:?}");
        let (compared, full) = compare_with_model(&file, "main", &source(&file))
            .unwrap_or_else(|error| panic!("{error}"));
        let refinement = verdicts(&run(&checked, "main"))
            .into_iter()
            .filter(|((_, property), _)| property.starts_with('a'))
            .collect::<Vec<_>>();
        println!("(a) {file}: {compared} jobs equal, {full} states mapped; {refinement:?}");
        assert!(!refinement.is_empty(), "{file}: no refinement job");
        jobs += compared;
        states += full;
    }
    println!(
        "(a) {} models, {jobs} jobs equal, {states} states",
        SAFE.len()
    );
}

#[test]
fn refines_views_that_are_unsafe_are_not_proved_safe() {
    for name in UNSAFE {
        let file = file(name);
        let text = source(&file);
        let checked = load(&file, None).unwrap_or_else(|error| panic!("{file}: {error}"));
        let view = spec_view(&checked, "main");
        let with = verdicts(&run(&checked, "main"));
        let model = load(&file, Some(&without_view(&text, "v"))).unwrap();
        let without = verdicts(&run(&model, "main"));
        let reasons = match &view.safety {
            check::ViewSafety::Unknown { reasons } => reasons
                .iter()
                .map(|reason| reason.text.as_str())
                .collect::<Vec<_>>(),
            check::ViewSafety::ProvedSafe { .. } => vec![],
        };
        println!("(b) {file}: {reasons:?}\n  with view: {with:?}\n  without:   {without:?}");
        assert_ne!(with, without, "{file}: the view changes no verdict");
        assert!(
            !view.proved_safe(),
            "FAULT OF THE RULE: {file} is proved safe and its view changes a verdict"
        );
    }
}

#[test]
fn refines_view_mutants_that_change_a_verdict_are_not_proved_safe() {
    let (mut total, mut proved, mut changed) = (0, 0, 0);
    for name in SAFE {
        let file = file(name);
        for (dropped, mutant) in mutants(&source(&file), "shown") {
            total += 1;
            let checked = load(&file, Some(&mutant)).unwrap();
            let safe = spec_view(&checked, "main").proved_safe();
            let with = verdicts(&run(&checked, "main"));
            let model = load(&file, Some(&without_view(&mutant, "shown"))).unwrap();
            let differs = with != verdicts(&run(&model, "main"));
            println!(
                "(c) {file} without {dropped}: {}, verdicts {}",
                if safe {
                    "proved safe"
                } else {
                    "not proved safe"
                },
                if differs { "CHANGE" } else { "equal" }
            );
            assert!(
                !(safe && differs),
                "FAULT OF THE RULE: {file} without {dropped} is proved safe and changes a verdict"
            );
            if safe {
                proved += 1;
                compare_with_model(&file, "main", &mutant)
                    .unwrap_or_else(|error| panic!("{error}"));
            }
            changed += usize::from(differs);
        }
    }
    println!("(c) {total} mutants: {proved} proved safe, {changed} change a verdict");
    assert!(
        changed > 0,
        "no mutant changes a verdict: the test has no force"
    );
}
