use super::*;

const SAME_EFFECT_PLAIN: &str = "state v: Int\nstate g: Bool\nstate h: Bool\nstate c: Int\n\n\
    init {\n  v = 0\n  g = False\n  h = True\n  c = 0\n}\n\n\
    action t {\n  require v < 1\n  next { v' = 1 }\n}\n\n\
    action gated {\n  require g\n  t\n}\n\n\
    action other {\n  require h\n  require v < 1\n  next { v' = 1 }\n}\n\n\
    action spin { next { c' = 1 - c } }\n\n\
    step {\n  choose {\n    gated\n    other\n    spin\n  }\n}\n\n\
    temporal reaches { eventually { v == 1 } }\n\n\
    spec main {\n  fair t\n  fair spin\n}\n";

fn fixture(file: &'static str, source: &'static str) -> (&'static str, String) {
    (file, source.to_string())
}

pub fn fault_models() -> Vec<Model> {
    let refines = |name: &str, abstract_module, model, expected| Model {
        name: name.to_string(),
        sources: vec![
            fixture("abs.tal", abstract_module),
            fixture("model.tal", model),
        ],
        expected,
    };
    let plain = |name: &str, model, expected| Model {
        name: name.to_string(),
        sources: vec![fixture("model.tal", model)],
        expected,
    };
    let (holds, fails) = ("Holds", "Counterexample");
    vec![
        refines(
            "fault1-parameter-values",
            include_str!("../../../fixtures/fair_matrix/parameter_values/abs.tal"),
            include_str!("../../../fixtures/fair_matrix/parameter_values/model.tal"),
            fails,
        ),
        refines(
            "fault2-frame",
            include_str!("../../../fixtures/fair_matrix/frame/abs.tal"),
            include_str!("../../../fixtures/fair_matrix/frame/model.tal"),
            fails,
        ),
        refines(
            "fault3-no-change-step",
            include_str!("../../../fixtures/fair_matrix/no_change_step/abs.tal"),
            include_str!("../../../fixtures/fair_matrix/no_change_step/model.tal"),
            fails,
        ),
        refines(
            "fault4-outer-guard-refines",
            include_str!("../../../fixtures/fair_matrix/outer_guard_refines/abs.tal"),
            include_str!("../../../fixtures/fair_matrix/outer_guard_refines/model.tal"),
            holds,
        ),
        plain(
            "fault5-outer-guard-plain",
            include_str!("../../../fixtures/fair_matrix/outer_guard_plain/model.tal"),
            fails,
        ),
        plain(
            "fault5-control-inline",
            include_str!("../../../fixtures/fair_matrix/outer_guard_plain/inline.tal"),
            fails,
        ),
        refines(
            "same-effect-path-refines",
            include_str!("../../../fixtures/fair_matrix/same_effect/abs.tal"),
            include_str!("../../../fixtures/fair_matrix/same_effect/model.tal"),
            fails,
        ),
        refines(
            "identity-mapping-keeps-its-type",
            include_str!("../../../fixtures/fair_matrix/identity_mapping/abs.tal"),
            include_str!("../../../fixtures/fair_matrix/identity_mapping/model.tal"),
            holds,
        ),
        plain("same-effect-path-plain", SAME_EFFECT_PLAIN, holds),
        plain(
            "fault5-control-no-fair",
            include_str!("../../../fixtures/fair_matrix/outer_guard_plain/nofair.tal"),
            fails,
        ),
    ]
}

pub fn component_regressions() -> Vec<Model> {
    let model = |name: &str, source: &'static str| Model {
        name: name.to_string(),
        sources: vec![
            fixture(
                "abs.tal",
                include_str!("../../../fixtures/fair_matrix/two_end_components/abs.tal"),
            ),
            fixture("model.tal", source),
        ],
        expected: "Counterexample",
    };
    vec![
        model(
            "strong-two-end-components",
            include_str!("../../../fixtures/fair_matrix/two_end_components/model.tal"),
        ),
        model(
            "strong-two-end-components-swapped",
            include_str!("../../../fixtures/fair_matrix/two_end_components/model_swapped.tal"),
        ),
    ]
}

pub fn guard_regressions() -> Vec<Model> {
    let (holds, fails) = ("Holds", "Counterexample");
    use {Domain as D, Guard as G, Run as R, Shape as P, Strength as S};
    let rows = [
        (S::Strong, D::None, G::Path, P::Refines, R::Toggles, fails),
        (S::Weak, D::None, G::Path, P::Refines, R::Toggles, holds),
        (
            S::Strong,
            D::None,
            G::NestedOuter,
            P::Refines,
            R::Toggles,
            fails,
        ),
        (
            S::Strong,
            D::None,
            G::NestedInner,
            P::Refines,
            R::Toggles,
            fails,
        ),
        (S::Strong, D::None, G::Inline, P::Refines, R::Toggles, fails),
        (S::Strong, D::Equal, G::Path, P::Refines, R::Toggles, fails),
        (S::Strong, D::Larger, G::Path, P::Refines, R::Toggles, fails),
        (S::Weak, D::Larger, G::Path, P::Refines, R::Toggles, holds),
        (
            S::Weak,
            D::None,
            G::Path,
            P::Refines,
            R::KeepsEnabled,
            fails,
        ),
        (
            S::Weak,
            D::None,
            G::NestedInner,
            P::Refines,
            R::KeepsEnabled,
            fails,
        ),
        (
            S::Weak,
            D::None,
            G::Inline,
            P::Refines,
            R::KeepsEnabled,
            fails,
        ),
        (
            S::Weak,
            D::Equal,
            G::Path,
            P::Refines,
            R::KeepsEnabled,
            fails,
        ),
        (
            S::Weak,
            D::Larger,
            G::Path,
            P::Refines,
            R::KeepsEnabled,
            fails,
        ),
        (
            S::Strong,
            D::None,
            G::Path,
            P::Refines,
            R::NeverEnabled,
            holds,
        ),
        (S::Weak, D::Larger, G::Path, P::Refines, R::Takes, fails),
        (S::Weak, D::None, G::Path, P::Plain, R::Toggles, fails),
        (S::Strong, D::None, G::Path, P::Plain, R::Toggles, holds),
        (S::Weak, D::Larger, G::Path, P::Plain, R::Toggles, fails),
        (S::Weak, D::None, G::Path, P::Plain, R::KeepsEnabled, holds),
        (
            S::Weak,
            D::None,
            G::NestedInner,
            P::Plain,
            R::Toggles,
            fails,
        ),
    ];
    rows.into_iter()
        .map(|(strength, domain, guard, shape, run, expected)| {
            let case = Case {
                strength,
                domain,
                frame: Frame::All,
                guard,
                second: Second::None,
                shape,
                run,
            };
            Model {
                name: case.name(),
                sources: case.sources(),
                expected,
            }
        })
        .collect()
}

pub fn second_path_regressions() -> Vec<Model> {
    let (holds, fails) = ("Holds", "Counterexample");
    let rows = [
        (Second::SameEffect, Shape::Refines, Run::NeverEnabled, fails),
        (Second::SameEffect, Shape::Refines, Run::Toggles, fails),
        (Second::OtherValue, Shape::Refines, Run::NeverEnabled, holds),
        (Second::OtherValue, Shape::Refines, Run::Toggles, holds),
        (Second::GuardedOff, Shape::Refines, Run::NeverEnabled, holds),
        (Second::GuardedOff, Shape::Refines, Run::Toggles, holds),
        (Second::SameEffect, Shape::Plain, Run::NeverEnabled, holds),
        (Second::SameEffect, Shape::Plain, Run::Toggles, holds),
        (Second::OtherValue, Shape::Plain, Run::NeverEnabled, fails),
        (Second::OtherValue, Shape::Plain, Run::Toggles, fails),
        (Second::GuardedOff, Shape::Plain, Run::NeverEnabled, fails),
        (Second::GuardedOff, Shape::Plain, Run::Toggles, fails),
    ];
    rows.into_iter()
        .map(|(second, shape, run, expected)| {
            let case = Case {
                strength: Strength::Weak,
                domain: Domain::None,
                frame: Frame::All,
                guard: Guard::Path,
                second,
                shape,
                run,
            };
            Model {
                name: case.name(),
                sources: case.sources(),
                expected,
            }
        })
        .collect()
}

pub fn implication_models() -> Vec<Model> {
    let (holds, fails) = ("Holds", "Counterexample");
    let count = "action inc {\n  require x < 5\n  next { x' = x + 1 }\n}\n";
    let cycle = format!("{count}action wrap {{\n  require x == 5\n  next {{ x' = 1 }}\n}}\n");
    let gated = "action inc {\n  require x < 5\n  next { x' = x + 1 }\n}\n\
                 action gated {\n  require g\n  inc\n}\n\
                 action flip { next { g' = !g } }\n";
    let stop = "  allow Deadlock\n";
    let rows: [(&str, u32, &str, &str, &str, &str); 9] = [
        ("weak", 1, count, "inc", "  fair inc\n", holds),
        ("strong", 1, count, "inc", "  strong fair inc\n", holds),
        ("no_fair", 1, count, "inc", "", fails),
        ("p_false", 2, count, "inc", "", holds),
        ("p_false_fair", 2, count, "inc", "  fair inc\n", holds),
        (
            "wrap",
            1,
            &cycle,
            "choose {\n    inc\n    wrap\n  }",
            "  fair inc\n  fair wrap\n",
            fails,
        ),
        (
            "gated_weak",
            1,
            gated,
            "choose {\n    gated\n    flip\n  }",
            "  fair inc\n  fair flip\n",
            fails,
        ),
        (
            "gated_strong",
            1,
            gated,
            "choose {\n    gated\n    flip\n  }",
            "  strong fair inc\n  fair flip\n",
            holds,
        ),
        (
            "gated_p_false",
            2,
            gated,
            "choose {\n    gated\n    flip\n  }",
            "  fair inc\n  fair flip\n",
            holds,
        ),
    ];
    rows.into_iter()
        .map(|(name, start, actions, step, fair, expected)| {
            let source = format!(
                "state x: Int\nstate g: Bool\n\ninit {{\n  x = {start}\n  g = False\n}}\n\n\
                 {actions}\nstep {{\n  {step}\n}}\n\n\
                 temporal liveness {{ x == 1 => eventually {{ always {{ x == 5 }} }} }}\n\n\
                 spec main {{\n{stop}{fair}}}\n"
            );
            Model {
                name: format!("implication-{name}"),
                sources: vec![("model.tal", source)],
                expected,
            }
        })
        .collect()
}
