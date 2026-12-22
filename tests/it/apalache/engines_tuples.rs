use super::engines::{ENGINES, actual, check, job, tools_available};
use crate::support::parse_file;
use talia::{backend, check as checker};

fn holds(engine: &str) -> &'static str {
    if matches!(engine, "native" | "tlc") {
        "Holds"
    } else {
        "BoundedHolds"
    }
}

const TUPLE_FORMS: [&str; 13] = [
    "<structural>",
    "map_key",
    "set_element",
    "member",
    "compared",
    "position",
    "three",
    "filter_of_two",
    "image",
    "lookup_of_two",
    "pattern_all",
    "pattern_any",
    "pattern_image",
];

#[test]
fn a_tuple_of_one_element_type_has_its_type_in_the_apalache_text_only() {
    let declarations = parse_file("tests/fixtures/contracts/tuples_of_one_type.tal");
    let checked = checker::check(declarations).unwrap();
    let tlc = backend::compile(&checked, "Model").unwrap();
    let source = &tlc.artifacts.source;
    assert!(!source.contains("TaliaTuple_"), "{source}");
    assert!(source.contains("<<v_n, 6>>"), "{source}");
    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let source = &apalache.artifacts.source;
    assert!(
        source.contains("\\* @type: (a, b) => <<a, b>>;\nTaliaTuple_2("),
        "{source}"
    );
    assert!(
        source.contains("\\* @type: (a, b, c) => <<a, b, c>>;\nTaliaTuple_3("),
        "{source}"
    );
    assert!(source.contains("TaliaTuple_2(v_n, 6)"), "{source}");
    assert!(!source.contains("<<v_n, 6>>"), "{source}");
    assert!(
        !source.contains("TaliaTuple_2(5, 6) \\notin {5}"),
        "{source}"
    );

    let mixed = "state n: Int\ninit { n = 0 }\nstep { next { n' = 1 - n } }\n\
                 invariant p { {(n, True): 11}[(n, True)] == 11 }\nspec main {}\n";
    let mixed = checker::check(talia::parser::parse("mixed.tal", mixed).unwrap()).unwrap();
    let mixed = backend::compile_apalache(&mixed, "Model", Some(1)).unwrap();
    let source = &mixed.artifacts.source;
    assert!(!source.contains("TaliaTuple_"), "{source}");
    assert!(source.contains("<<v_n, TRUE>>"), "{source}");
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_range_that_apalache_cannot_build_is_a_located_refusal() {
        let test = "a_range_that_apalache_cannot_build_is_a_located_refusal";
        talia::test_tools::require_tool("Java/TLC", talia::trace::discover(), test);
        talia::test_tools::require_tool("Apalache", talia::trace::discover_apalache(), test);
        let path = "tests/fixtures/contracts/range_state_bound.tal";
        for engine in ["native", "tlc"] {
            let report = check(path, engine);
            for property in ["<structural>", "counted", "filtered", "image"] {
                assert_eq!(actual(&report, property), "Holds", "{engine}: {report:#}");
            }
        }
        let report = check(path, "apalache");
        for property in ["<structural>", "counted"] {
            assert_eq!(actual(&report, property), "BoundedHolds", "{report:#}");
        }
        let form = "not supported on the Apalache engine yet: a range whose bound is not a \
                constant, in a form where Apalache builds the set";
        for (property, place) in [("filtered", "13:28"), ("image", "15:57")] {
            assert_eq!(actual(&report, property), "ToolError", "{report:#}");
            let error = job(&report, property)["error"].as_str().unwrap_or_default();
            assert_eq!(
                error,
                format!("Talia {path}:{place}: {form}"),
                "{property}: {report:#}"
            );
        }
    }

    #[test]
    fn an_absent_tuple_key_is_one_located_error_on_every_engine() {
        if !tools_available("an_absent_tuple_key_is_one_located_error_on_every_engine") {
            return;
        }
        let path = "tests/fixtures/contracts/tuple_lookup_absent.tal";
        let place = "tuple_lookup_absent.tal:10:19: map lookup key is absent";
        for engine in ENGINES {
            let report = check(path, engine);
            assert_eq!(
                actual(&report, "found"),
                "ToolError",
                "{engine}: {report:#}"
            );
            let error = job(&report, "found")["error"].as_str().unwrap_or_default();
            assert!(error.contains(place), "{engine}: {report:#}");
        }
    }

    #[test]
    fn tuples_of_one_element_type_agree_on_every_engine() {
        if !tools_available("tuples_of_one_element_type_agree_on_every_engine") {
            return;
        }
        let path = "tests/fixtures/contracts/tuples_of_one_type.tal";
        for engine in ENGINES {
            let report = check(path, engine);
            for property in TUPLE_FORMS {
                assert_eq!(
                    actual(&report, property),
                    holds(engine),
                    "{engine}: {property}: {report:#}"
                );
            }
            assert_eq!(actual(&report, "second"), "Witness", "{engine}: {report:#}");
        }
    }
}
