use super::tool_apalache_inductive::{assert_replayed_cti, job, talia_check};
use super::*;

fn note(literals: &[&str]) -> String {
    format!(
        "the step starts each String from the {} string literals of the model (scenario \
         values included), not from every string: {}",
        literals.len(),
        literals
            .iter()
            .map(|literal| format!("{literal:?}"))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn starts_from_each_literal(name: &str, literals: &[&str], twin: Option<&str>) {
    if support::skip_without("Apalache", apalache().is_some(), name) {
        return;
    }
    let path = format!("tests/fixtures/inductive/{name}.tal");
    let mut proved = Vec::new();
    for invariant in ["no_hits", "no_hits_unless_special"] {
        let (code, report, text) =
            talia_check(&path, &["--engine", "apalache", "--inductive", invariant]);
        let result = job(&report, invariant, "apalache");
        assert_eq!(result["dependency_note"], note(literals), "{result:#}");
        assert!(
            text.contains(&format!("note: {}", note(literals))),
            "{text}"
        );
        if invariant == "no_hits" {
            assert_eq!(code, Some(1), "{path}: {text}");
            assert_replayed_cti(result);
            assert_eq!(
                result["trace"]["steps"][1]["action"]["name"], "from_special",
                "{result:#}"
            );
        } else {
            assert_eq!(code, Some(0), "{path}: {text}");
            assert_eq!(result["actual"], "InductiveHolds", "{result:#}");
            assert!(text.contains("inductive: proved"), "{text}");
        }
        proved.push((invariant, result["actual"] == "InductiveHolds"));
    }
    let Some(twin) = twin else {
        return;
    };
    let twin = format!("tests/fixtures/inductive/{twin}.tal");
    let (_, report, text) = talia_check(&twin, &["--engine", "native"]);
    for (invariant, proved) in proved {
        let native = job(&report, invariant, "native");
        assert_eq!(
            native["actual"] == "Holds",
            proved,
            "{twin} {invariant}: {native:#}\n{text}"
        );
    }
}

macro_rules! string_kinds {
    ($($test:ident: $name:literal, [$($literal:literal),*], $twin:expr;)*) => {
        $(
            #[test]
            fn $test() {
                starts_from_each_literal($name, &[$($literal),*], $twin);
            }
        )*
    };
}

string_kinds! {
    starts_a_string_from_each_literal: "string", ["a", "b"], Some("string_by_hand");
    starts_a_string_from_a_literal_of_a_scenario: "string_param", ["a", "c"],
        Some("string_param_by_hand");
    starts_a_set_of_strings_from_each_set_of_literals: "string_set", ["a", "b"], None;
    starts_a_map_of_strings_from_each_map_of_literals: "string_map", ["a", "b"], None;
    starts_a_string_field_from_each_literal: "string_record", ["a", "b"], None;
    starts_an_option_of_a_string_from_each_literal: "string_option", ["a", "b"], None;
}

#[test]
fn starts_a_string_from_a_literal_of_the_invariant() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "starts_a_string_from_a_literal_of_the_invariant",
    ) {
        return;
    }
    let path = "tests/fixtures/inductive/string_invariant.tal";
    let (code, report, text) = talia_check(path, &["--engine", "apalache", "--inductive", "known"]);
    assert_eq!(code, Some(1), "{text}");
    let result = job(&report, "known", "apalache");
    assert_replayed_cti(result);
    assert_eq!(
        result["dependency_note"],
        note(&["a", "b", "z"]),
        "{result:#}"
    );
}

#[test]
fn a_string_with_no_literal_in_the_model_is_refused() {
    let temporary = TempDir::new();
    for (ty, source) in [
        (
            "Set(String)",
            "state flag: Bool\nstate held: Set(String)\ninit {\n  flag = False\n  held = {}\n}\n\
             step { next { flag' = !flag } }\ninvariant ok { flag || !flag }\nspec main {}\n",
        ),
        (
            "String",
            "param names: Set(String)\nstate held: String\n\
             init { choose n in names { held = n } }\n\
             step { next {} }\ninvariant ok { held == held }\n\
             scenario none { names = {} }\nspec main {\n  run none\n}\n",
        ),
    ] {
        let path = temporary.0.join("empty.tal");
        fs::write(&path, source).unwrap();
        let path = path.to_string_lossy().to_string();
        let (code, report, text) =
            talia_check(&path, &["--engine", "apalache", "--inductive", "ok"]);
        assert_eq!(code, Some(1), "{ty}: {text}");
        let refused = job(&report, "ok", "apalache");
        assert_eq!(refused["actual"], "ToolError", "{refused:#}");
        let error = refused["error"].as_str().unwrap();
        let expected = format!(
            "{path}:2:1: {}: the state held has the type {ty}, and the model has no string \
             literal, so a String has no value to start from; this version of Talia has no \
             inductive check of this model",
            trace::APALACHE_INDUCTIVE_REFUSAL
        );
        assert_eq!(error, expected, "{ty}");
        assert!(!text.contains("inductive: proved"), "{text}");
    }
}
