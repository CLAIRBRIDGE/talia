use super::*;

fn checked(source: &str) -> Checked {
    crate::check::check(crate::parser::parse("legacy-share.tal", source).unwrap()).unwrap()
}

#[test]
fn legacy_shared_map_expression_growth_is_linear() {
    let model = checked("state x: Int\ninit { x = 0 }\nstep { next {} }\nspec main {}\n");
    let mut emitter = Emitter {
        model: &model,
        names: BTreeMap::new(),
        indices: BTreeMap::new(),
        serial: 0,
    };
    let mut expression = "original_map".to_string();
    for i in 0..1000 {
        expression = emitter.insert(&expression, &i.to_string(), "TRUE");
    }
    assert_eq!(expression.matches("original_map").count(), 1);
    assert_eq!(expression.matches("LET ").count(), 1000);
    assert!(expression.len() < 250_000, "{}", expression.len());
}

mod tool_tlc {
    use super::*;

    #[test]
    fn legacy_shared_insertions_match_unfactored_tlc_results() {
        if crate::test_tools::skip_without(
            "Java/TLC",
            crate::trace::discover().is_ok(),
            "legacy_shared_insertions_match_unfactored_tlc_results",
        ) {
            return;
        }
        let source = "state m: Map(Int, Int)\n\
init { m = map.from_keys(set.of(0), fn(k) { 0 }) }\n\
step { next { m' = map.insert(map.insert(m, 1, 3), 0, 2) } }\n\
invariant sound { all k in map.keys(m) { m[k] >= 0 } }\n\
reach updated { m[0] == 2 }\nspec main {}\n";
        let model = checked(source);
        let compilation = crate::backend::compile(&model, "Model").unwrap();
        let mut build = emit(&model, "Model").unwrap();
        let shared = crate::trace::check(
            &build,
            &compilation.source,
            &model,
            std::time::Duration::from_secs(30),
            false,
        )
        .unwrap();
        assert!(shared.matched(), "{}", shared.human());
        while let Some(start) = build.source.rfind("(LET ") {
            let suffix = &build.source[start + 5..];
            let (name, rest) = suffix.split_once(" == ").unwrap();
            let mut depth = 0i32;
            let mut split = None;
            for (offset, character) in rest.char_indices() {
                if depth == 0 && rest[offset..].starts_with(" IN ") {
                    split = Some(offset);
                    break;
                }
                match character {
                    '(' | '[' | '{' => depth += 1,
                    ')' | ']' | '}' => depth -= 1,
                    _ => {}
                }
            }
            let split = split.unwrap();
            let value = &rest[..split];
            let body = &rest[split + 4..];
            let mut depth = 0i32;
            let end = body
                .char_indices()
                .find_map(|(offset, character)| {
                    match character {
                        '(' | '[' | '{' => depth += 1,
                        ')' if depth == 0 => return Some(offset),
                        ')' | ']' | '}' => depth -= 1,
                        _ => {}
                    }
                    None
                })
                .unwrap();
            let expanded = body[..end].replace(name, value);
            let length = 5 + name.len() + 4 + split + 4 + end + 1;
            build.source.replace_range(start..start + length, &expanded);
        }
        let unfactored = crate::trace::check(
            &build,
            &compilation.source,
            &model,
            std::time::Duration::from_secs(30),
            false,
        )
        .unwrap();
        assert_eq!(shared.json(), unfactored.json());
        assert_eq!(shared.human(), unfactored.human());
    }
}
