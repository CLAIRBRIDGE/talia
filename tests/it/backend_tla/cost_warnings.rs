use talia::{check, parser};

#[test]
fn cost_permutation_warning_threshold_and_unknown() {
    for (set, warning) in [("1..9", false), ("1..10", true), ("input", false)] {
        let source = format!(
            "param input: Set(Int)\nstate lists: Set(List(Int))\ninit {{ lists = list.permutations({set}) }}\nstep {{ next {{}} }}\n"
        );
        let model = check::check(parser::parse("warning.tal", &source).unwrap()).unwrap();
        let warnings = check::warnings(&model)
            .into_iter()
            .filter(|w| w.kind == check::CheckWarningKind::LargePermutations)
            .collect::<Vec<_>>();
        assert_eq!(warnings.len(), usize::from(warning), "{set}");
        if warning {
            assert!(
                warnings[0]
                    .message
                    .ends_with("has up to 10! = 3,628,800 elements; every engine enumerates them")
            );
            assert_eq!(warnings[0].span.line, 3);
        }
    }
}

#[test]
fn cost_permutation_warning_preserves_source_and_local_scope() {
    for (parameter, expected) in [("Set(Int)", false), ("Set(1..10)", true)] {
        let source = format!(
            "fn permutations(values: {parameter}) -> Set(List(Int)) {{ list.permutations( values ) }}\nstate lists: Set(List(Int))\ninit {{ lists = {{}} }}\nstep {{ next {{}} }}\n"
        );
        let provider = talia::modules::FileMapProvider::new(std::collections::BTreeMap::from([(
            "model.tal".into(),
            source,
        )]))
        .unwrap();
        let project = talia::modules::load(&provider, "model.tal").unwrap();
        let model = check::check_with_names(project.declarations, project.names).unwrap();
        let warnings = check::warnings(&model)
            .into_iter()
            .filter(|w| w.kind == check::CheckWarningKind::LargePermutations)
            .collect::<Vec<_>>();
        assert_eq!(warnings.len(), usize::from(expected));
        if expected {
            assert!(
                warnings[0]
                    .message
                    .starts_with("list.permutations(values) has up to 10!")
            );
        }
    }
}
