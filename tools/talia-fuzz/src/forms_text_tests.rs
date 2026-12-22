use crate::forms_text::{
    Files, alias, forms, helper, kind, refine_self, rename, types_module, wrap,
};

fn model() -> Files {
    let main = "type Mode {\n  A\n  B\n}\n\nstate m: Map(Mode, Bool)\nstate t: 0..1\n\ninit {\n  m = {A: True}\n  t = 0\n}\n\naction s0 {\n  require t == 0\n  next {\n    t' = 1\n    m' = map.insert(m, B, False)\n  }\n}\n\nstep {\n  choose {\n    s0\n  }\n}\n\ninvariant ok { t <= 1 }\n\nspec main {\n  allow Deadlock\n}\n";
    vec![("main.tal".to_string(), main.to_string())]
}

fn text<'a>(files: &'a Files, path: &str) -> &'a str {
    &files.iter().find(|(p, _)| p == path).expect("the file").1
}

#[test]
fn rename_changes_user_names_and_keeps_built_in_names() {
    let form = rename(&model());
    let main = text(&form.files, "main.tal");
    assert!(main.contains("state m_q: Map(ModeQ, Bool)"));
    assert!(main.contains("map.insert(m_q, BQ, False)"));
    assert!(main.contains("spec main {"));
    assert_eq!(form.job_name("ok"), "ok_q");
    assert_eq!(form.job_name("<structural>"), "<structural>");
}

#[test]
fn the_step_goes_into_a_helper_action() {
    let form = helper(&model()).expect("the model has a step");
    let main = text(&form.files, "main.tal");
    assert!(
        main.contains("pub action step_all {\n  choose {\n    s0\n  }\n}\n\nstep { step_all }")
    );
}

#[test]
fn the_wrapper_is_one_more_level_and_names_its_jobs() {
    let form = wrap(&model()).expect("the spec only allows deadlock");
    assert!(text(&form.files, "main.tal").contains("inst w = inner()"));
    assert!(text(&form.files, "inner.tal").contains("spec behavior {"));
    assert_eq!(form.job_name("ok"), "w.ok");
}

#[test]
fn a_spec_with_fairness_has_no_wrapper() {
    let mut files = model();
    files[0].1 = files[0]
        .1
        .replace("  allow Deadlock\n", "  allow Deadlock\n  fair s0\n");
    assert!(wrap(&files).is_none());
}

#[test]
fn the_types_go_into_a_module_in_three_styles() {
    let star = types_module(&model(), "star").expect("the entry has a type");
    assert!(text(&star.files, "main.tal").starts_with("use type_defs *\n\nstate m"));
    assert!(text(&star.files, "type_defs.tal").starts_with("type Mode {"));
    let names = types_module(&model(), "names").expect("the entry has a type");
    assert!(text(&names.files, "main.tal").starts_with("use type_defs { Mode, A, B }"));
    let qualified = types_module(&model(), "qualified").expect("the entry has a type");
    let main = text(&qualified.files, "main.tal");
    assert!(main.starts_with("use type_defs { A, B }"));
    assert!(main.contains("state m: Map(type_defs.Mode, Bool)"));
}

#[test]
fn the_identity_refinement_maps_each_state_of_the_copy() {
    let form = refine_self(&model(), "main.tal").expect("the entry has a step and states");
    let main = text(&form.files, "main.tal");
    assert!(main.contains("inst target = main_abs() maps {\n  m = m\n  t = t\n}"));
    assert!(main.contains("spec main {\n  refines target\n  allow Deadlock"));
    assert!(main.starts_with("use main_types *\nuse main_abs\n"));
    assert!(text(&form.files, "main_abs.tal").contains("spec behavior {"));
    assert_eq!(kind(&form.name), "refines_self");
    assert_eq!(form.job_name_in_module("ok").as_deref(), Some("main.ok"));
}

#[test]
fn a_use_line_gets_an_alias() {
    let files = vec![
        (
            "main.tal".to_string(),
            "use m1\n\ninst c = m1()\n".to_string(),
        ),
        ("m1.tal".to_string(), "state y: 0..1\n".to_string()),
    ];
    let form = alias(&files).expect("the entry has a use line");
    assert_eq!(
        text(&form.files, "main.tal"),
        "use m1 as m1_al\n\ninst c = m1_al()\n"
    );
    assert!(alias(&model()).is_none());
}

#[test]
fn a_model_of_one_file_has_seven_forms() {
    let names: Vec<String> = forms(&model()).into_iter().map(|f| f.name).collect();
    assert_eq!(
        names,
        [
            "rename",
            "choose_helper",
            "wrap",
            "types_module_star",
            "types_module_names",
            "types_module_qualified",
            "refines_self@main"
        ]
    );
}
