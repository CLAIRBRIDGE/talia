use super::*;
use std::collections::BTreeSet;

fn inline_diagnostics(source: &str) -> BTreeSet<&str> {
    let mut texts = BTreeSet::new();
    for marker in ["error(\"", "Err(\""] {
        for rest in source.split(marker).skip(1) {
            texts.insert(rest.split('"').next().unwrap());
        }
    }
    for rest in source.split("message:").skip(1) {
        if let Some(rest) = rest.trim_start().strip_prefix('"') {
            texts.insert(rest.split('"').next().unwrap());
        }
    }
    for marker in ["message: if ", "error(if "] {
        for rest in source.split(marker).skip(1) {
            let branch = rest.split("})").next().unwrap();
            texts.extend(branch.split('"').skip(1).step_by(2));
        }
    }
    texts
}

#[test]
fn builtin_diagnostic_inventory_matches_the_engine() {
    let sources = [
        include_str!("../../../explore/list_builtins.rs"),
        include_str!("../../../explore/collections.rs"),
        include_str!("../../../explore/operators.rs"),
        include_str!("../../../explore/compiled_eval/ops.rs"),
        include_str!("../../../explore/compiled_eval.rs"),
        include_str!("../../../explore/compiled_eval/maps.rs"),
        include_str!("../../../explore/compiled_eval/maps/reads.rs"),
        include_str!("../../../explore/compiled_eval/scalars.rs"),
        include_str!("../../../explore/compiled_eval/operand.rs"),
        include_str!("../../../explore/compiled_eval/calls.rs"),
        include_str!("../../../explore/compiled_eval/maps/builtins.rs"),
        include_str!("../../../explore/compiled_eval/sets/builtins.rs"),
        include_str!("../../../explore/compiled_eval/calls/builtins.rs"),
    ];
    let excluded = [
        "list.index_of element is absent",
        "list.bounded length must be nonnegative",
        "list.bounded result is too large",
        "set of subsets is too large",
        "functions.to_list length must be nonnegative",
        "expected a set value",
        "expected a map value",
        "application target is not a function",
        "value has no runtime binding",
        "internal error: primed state value has no successor binding",
        "internal error: after-state expression has no successor binding",
        "temporal expression is not checked by the native explorer",
        "map update key is outside the fixed domain",
        "case has no matching arm",
    ];
    let actual: BTreeSet<_> = sources.into_iter().flat_map(inline_diagnostics).collect();
    let expected: BTreeSet<_> = ADMITTED
        .iter()
        .copied()
        .filter(|text| {
            *text != crate::explore::NATIVE_INTEGER_LIMIT && *text != "assumption is false"
        })
        .chain(excluded)
        .collect();
    assert_eq!(actual, expected, "reclassify changed builtin diagnostics");
    for message in actual {
        let detail = format!("Talia Spec.tal:4:2: {message}");
        assert_eq!(
            evaluation(&detail),
            !excluded.contains(&message),
            "{message}"
        );
    }
}

#[test]
fn integer_limit_uses_the_engine_diagnostic() {
    let message = crate::explore::NATIVE_INTEGER_LIMIT;
    assert!(ADMITTED.contains(&message));
    assert!(evaluation(&format!("Talia Spec.tal:4:2: {message}")));
}
