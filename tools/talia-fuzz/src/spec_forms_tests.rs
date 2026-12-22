use serde_json::json;

use crate::{
    forms_text::{Files, alias, refine_self, rename, wrap},
    generated::harness::Outcome,
    mask::names_of,
    oracle::Class,
    spec_forms::{ERROR_DIFFERS, ERROR_PAIRS, REFUSED_DIFFERS, REFUSED_PAIRS, compare},
};

fn model() -> Files {
    let main = "state v: 0..3\n\ninit {\n  v = 0\n}\n\naction up {\n  next { v' = v + 1 }\n}\n\nstep {\n  choose {\n    up\n  }\n}\n\ninvariant low { v <= 3 }\n\nspec main {\n  allow Deadlock\n}\n";
    vec![("main.tal".to_string(), main.to_string())]
}

fn report(jobs: &[(&str, &str, &str)]) -> Outcome {
    let jobs: Vec<_> = jobs
        .iter()
        .map(|(property, actual, error)| json!({ "property": property, "scenario": "main", "actual": actual, "error": error }))
        .collect();
    Outcome::Report(Vec::new(), json!({ "jobs": jobs }))
}

const RANGE: &str = "Talia main.tal:8:10: v is outside its declared range";

#[test]
fn the_same_error_under_new_names_is_the_same() {
    let files = model();
    let form = rename(&files);
    let base = report(&[("low", "ToolError", RANGE)]);
    let renamed = report(&[(
        "low_q",
        "ToolError",
        "Talia main.tal:8:10: v_q is outside its declared range",
    )]);
    let mut tallies = Vec::new();
    assert!(
        compare(
            &base,
            &files,
            &form,
            &renamed,
            &names_of(&files),
            &mut tallies
        )
        .is_empty()
    );
    assert_eq!(tallies, vec![ERROR_PAIRS.to_string()]);
}

#[test]
fn another_error_under_the_same_verdict_word_is_a_finding() {
    let files = model();
    let form = rename(&files);
    let base = report(&[("low", "ToolError", RANGE)]);
    let other = report(&[(
        "low_q",
        "ToolError",
        "Talia main.tal:8:10: map lookup key is absent",
    )]);
    let mut tallies = Vec::new();
    let found = compare(
        &base,
        &files,
        &form,
        &other,
        &names_of(&files),
        &mut tallies,
    );
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].0, Class::Rewrite);
    assert!(found[0].1.contains("with another error"));
    assert_eq!(
        tallies,
        vec![ERROR_PAIRS.to_string(), ERROR_DIFFERS.to_string()]
    );
}

#[test]
fn the_same_error_one_level_deeper_is_the_same() {
    let files = model();
    let form = wrap(&files).expect("the model has a wrapper");
    let base = report(&[("low", "ToolError", RANGE)]);
    let wrapped = report(&[(
        "w.low",
        "ToolError",
        "Talia inner.tal:8:10: w.v is outside its declared range",
    )]);
    assert!(
        compare(
            &base,
            &files,
            &form,
            &wrapped,
            &names_of(&files),
            &mut Vec::new()
        )
        .is_empty()
    );
}

#[test]
fn two_refusals_are_compared_by_their_message() {
    let files = model();
    let form = rename(&files);
    let refused = |message: &str| Outcome::Rejected(message.to_string());
    let base = refused("main.tal:8:10: unknown name v");
    let mut tallies = Vec::new();
    let same = refused("main.tal:8:10: unknown name v_q");
    assert!(compare(&base, &files, &form, &same, &names_of(&files), &mut tallies).is_empty());
    let other = refused("main.tal:1:1: incompatible types: Int and Bool");
    assert_eq!(
        compare(
            &base,
            &files,
            &form,
            &other,
            &names_of(&files),
            &mut tallies
        )
        .len(),
        1
    );
    assert_eq!(
        tallies,
        vec![
            REFUSED_PAIRS.to_string(),
            REFUSED_PAIRS.to_string(),
            REFUSED_DIFFERS.to_string()
        ]
    );
}

fn differs(base_error: &str, form_error: &str) -> bool {
    let files = model();
    let form = rename(&files);
    let base = report(&[("low", "ToolError", base_error)]);
    let other = report(&[("low_q", "ToolError", form_error)]);
    !compare(
        &base,
        &files,
        &form,
        &other,
        &names_of(&files),
        &mut Vec::new(),
    )
    .is_empty()
}

#[test]
fn another_user_name_in_the_error_is_a_finding() {
    assert!(differs(
        RANGE,
        "Talia main.tal:8:10: up_q is outside its declared range"
    ));
    assert!(differs(
        RANGE,
        "Talia main.tal:8:10: v is outside its declared range"
    ));
    assert!(!differs(
        RANGE,
        "Talia main.tal:8:10: v_q is outside its declared range"
    ));
}

#[test]
fn another_number_in_the_error_is_a_finding() {
    let base = "Talia main.tal:8:10: v is 4, outside its declared range 0..3";
    assert!(differs(
        base,
        "Talia main.tal:8:10: v_q is 5, outside its declared range 0..3"
    ));
    assert!(!differs(
        base,
        "Talia main.tal:8:10: v_q is 4, outside its declared range 0..3"
    ));
}

#[test]
fn another_place_in_the_error_is_a_finding_for_a_form_that_moves_no_text() {
    assert!(differs(
        RANGE,
        "Talia main.tal:9:10: v_q is outside its declared range"
    ));
    assert!(differs(
        RANGE,
        "Talia other.tal:8:10: v_q is outside its declared range"
    ));
    assert!(!differs(
        RANGE,
        "Talia main.tal:8:12: v_q is outside its declared range"
    ));
    assert!(differs(
        "Talia main.tal:3:3: v is outside its declared range",
        "Talia main.tal:3:5: v_q is outside its declared range"
    ));
    assert!(differs(
        "Talia main.tal:19:3: v is outside its declared range",
        "Talia main.tal:19:5: v_q is outside its declared range"
    ));
}

#[test]
fn the_place_is_not_compared_for_a_form_that_moves_text() {
    let files = model();
    let form = wrap(&files).expect("the model has a wrapper");
    let base = report(&[("low", "ToolError", RANGE)]);
    let moved = report(&[(
        "w.low",
        "ToolError",
        "Talia inner.tal:9:4: w.v is outside its declared range",
    )]);
    assert!(
        compare(
            &base,
            &files,
            &form,
            &moved,
            &names_of(&files),
            &mut Vec::new()
        )
        .is_empty()
    );
    let other = report(&[(
        "w.low",
        "ToolError",
        "Talia inner.tal:9:4: w.up is outside its declared range",
    )]);
    assert_eq!(
        compare(
            &base,
            &files,
            &form,
            &other,
            &names_of(&files),
            &mut Vec::new()
        )
        .len(),
        1
    );
}

#[test]
fn the_whole_text_is_compared_and_not_its_first_line() {
    let base = "Talia main.tal:8:10: v is outside its declared range\nnote: the value is 4";
    assert!(differs(
        base,
        "Talia main.tal:8:10: v_q is outside its declared range\nnote: the value is 5"
    ));
}

#[test]
fn the_alias_and_the_copy_of_the_form_are_taken_off_before_the_comparison() {
    let files = vec![
        (
            "main.tal".to_string(),
            "use m1\n\ninst c = m1()\n".to_string(),
        ),
        ("m1.tal".to_string(), "state y: 0..1\n".to_string()),
    ];
    let form = alias(&files).expect("the entry has a use line");
    let refused = |message: &str| Outcome::Rejected(message.to_string());
    let base = refused("main.tal:3:1: m1 has no state c.y; map one of: m1.y");
    let aliased = refused("main.tal:3:1: m1_al has no state c.y; map one of: m1.y");
    assert!(compare(&base, &files, &form, &aliased, &[], &mut Vec::new()).is_empty());
    let other = refused("main.tal:3:1: m1_al has no state c.z; map one of: m1.y");
    assert_eq!(
        compare(&base, &files, &form, &other, &[], &mut Vec::new()).len(),
        1
    );
}

#[test]
fn a_text_about_the_copy_is_not_the_text_about_the_model() {
    let files = model();
    let form = refine_self(&files, "main.tal").expect("the entry has a step and states");
    let base = report(&[("low", "ToolError", RANGE)]);
    let own = report(&[(
        "main.low",
        "ToolError",
        "Talia main.tal:12:10: v is outside its declared range",
    )]);
    assert!(
        compare(
            &base,
            &files,
            &form,
            &own,
            &names_of(&files),
            &mut Vec::new()
        )
        .is_empty()
    );
    let copy = report(&[(
        "main.low",
        "ToolError",
        "Talia main_abs.tal[main.tal::target]:8:10: target.v is outside its declared range",
    )]);
    let found = compare(
        &base,
        &files,
        &form,
        &copy,
        &names_of(&files),
        &mut Vec::new(),
    );
    assert_eq!(found.len(), 1);
    assert!(found[0].2.contains(": v is outside"));
    assert!(found[0].2.contains(": target.v is outside"));
}

#[test]
fn a_refusal_that_names_the_copy_is_a_difference() {
    let files = model();
    let form = refine_self(&files, "main.tal").expect("the entry has a step and states");
    let refused = |message: &str| Outcome::Rejected(message.to_string());
    let differs = |base: &str, form_text: &str| {
        !compare(
            &refused(base),
            &files,
            &form,
            &refused(form_text),
            &[],
            &mut Vec::new(),
        )
        .is_empty()
    };
    let base = "main.tal:1:1: the type of v contains the record Tree";
    assert!(!differs(
        base,
        "main_abs.tal[main.tal::target]:1:1: the type of v contains the record Tree"
    ));
    assert!(differs(
        base,
        "main_abs.tal[main.tal::target]:1:1: the type of target.v contains the record Tree"
    ));
    assert!(differs(
        base,
        "main.tal:1:1: the type of target.v contains the record Tree"
    ));
}

#[test]
fn a_refusal_inside_the_wrapped_module_uses_the_names_of_the_module() {
    let files = model();
    let form = wrap(&files).expect("the model has a wrapper");
    let refused = |message: &str| Outcome::Rejected(message.to_string());
    let differs = |base: &str, form_text: &str| {
        !compare(
            &refused(base),
            &files,
            &form,
            &refused(form_text),
            &[],
            &mut Vec::new(),
        )
        .is_empty()
    };
    let base = "main.tal:1:1: the type of v contains the record Tree";
    assert!(!differs(
        base,
        "inner.tal[main.tal::w]:1:1: the type of v contains the record Tree"
    ));
    assert!(differs(
        base,
        "inner.tal[main.tal::w]:1:1: the type of w.v contains the record Tree"
    ));
    assert!(differs(
        base,
        "inner.tal[main.tal::w]:1:1: the type of up contains the record Tree"
    ));
    let keys = "main.tal:1:1: m1 has no state v; map one of: v, m1.y";
    assert!(!differs(
        keys,
        "inner.tal[main.tal::w]:1:1: m1 has no state v; map one of: v, m1.y"
    ));
    assert!(differs(
        keys,
        "inner.tal[main.tal::w]:1:1: m1 has no state w.v; map one of: w.v, m1.y"
    ));
    assert!(!differs(
        base,
        "main.tal:1:1: the type of w.v contains the record Tree"
    ));
    assert!(differs(
        base,
        "main.tal:1:1: the type of v contains the record Tree"
    ));
}

#[test]
fn a_wrapped_text_must_name_the_path_through_the_wrapper() {
    let files = model();
    let form = wrap(&files).expect("the model has a wrapper");
    let base = report(&[("low", "ToolError", RANGE)]);
    let named = report(&[(
        "w.low",
        "ToolError",
        "Talia inner.tal:8:10: w.v is outside its declared range",
    )]);
    assert!(
        compare(
            &base,
            &files,
            &form,
            &named,
            &names_of(&files),
            &mut Vec::new()
        )
        .is_empty()
    );
    let dropped = report(&[(
        "w.low",
        "ToolError",
        "Talia inner.tal:8:10: v is outside its declared range",
    )]);
    assert_eq!(
        compare(
            &base,
            &files,
            &form,
            &dropped,
            &names_of(&files),
            &mut Vec::new()
        )
        .len(),
        1
    );
}
