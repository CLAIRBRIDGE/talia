use super::*;

pub(super) fn independent(
    factors: &[UpdatePaths],
    states: &BTreeSet<String>,
) -> Option<Vec<BTreeSet<String>>> {
    let mut summaries = Vec::new();
    for paths in factors {
        let mut bound = BTreeSet::new();
        let mut reads = BTreeSet::new();
        let mut writes = BTreeSet::new();
        let mut valid = true;
        paths.leaves(&mut |path| {
            bound.extend(path.bindings.iter().map(|(name, _)| name.clone()));
            for (name, pattern, _, _) in &path.binders {
                bound.insert(name.clone());
                if let Some(pattern) = pattern {
                    pattern_names(pattern, &mut bound);
                }
            }
            let mut expression = |value: &Expr| {
                crate::check::visit_syntax_expression(value, &mut |node| {
                    if let ExprKind::Name(name) | ExprKind::Prime(name) = &node.kind {
                        reads.insert(name.clone());
                    }
                })
            };
            for (_, value) in &path.bindings {
                expression(value);
            }
            for value in &path.conditions {
                expression(value);
            }
            for (_, _, domain, _) in &path.binders {
                expression(domain);
            }
            for update in &path.updates {
                expression(&update.target);
                expression(&update.value);
                if let Some(guard) = &update.guard {
                    expression(guard);
                }
                if let Some(root) = state_root(&update.target) {
                    writes.insert(root.to_owned());
                } else {
                    valid = false;
                }
            }
        });
        if !valid || !writes.is_subset(states) {
            return None;
        }
        summaries.push((bound, reads, writes));
    }
    let mut binding_owner = BTreeMap::new();
    let mut written = BTreeSet::new();
    for (index, (bound, _, writes)) in summaries.iter().enumerate() {
        for name in bound {
            if binding_owner.insert(name, index).is_some() {
                return None;
            }
        }
        for name in writes {
            if !written.insert(name) {
                return None;
            }
        }
    }
    for (index, (_, reads, _)) in summaries.iter().enumerate() {
        if reads
            .iter()
            .any(|name| binding_owner.get(name).is_some_and(|owner| *owner != index))
        {
            return None;
        }
    }
    Some(summaries.into_iter().map(|(_, _, writes)| writes).collect())
}

fn pattern_names(pattern: &Pattern, output: &mut BTreeSet<String>) {
    match pattern {
        Pattern::Name(name) => {
            output.insert(name.clone());
        }
        Pattern::Tuple(patterns) => {
            for pattern in patterns {
                pattern_names(pattern, output);
            }
        }
        Pattern::Constructor { fields, .. } => {
            output.extend(fields.iter().map(|f| f.binding.clone()))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn expression(text: &str) -> Expr {
        parser::parse_expression("factors.tal", text).unwrap()
    }
    fn alternatives(state: &str) -> UpdatePaths {
        UpdatePaths::Alternatives(
            (0..2)
                .map(|i| {
                    UpdatePaths::one(MappedUpdatePath {
                        updates: vec![Update {
                            target: expression(state),
                            value: expression(&i.to_string()),
                            guard: None,
                            uniform: false,
                            primed: true,
                            span: expression(state).span.clone(),
                        }],
                        ..Default::default()
                    })
                })
                .collect(),
        )
    }
    #[test]
    fn cost_independent_mapped_factors_keep_disjoint_write_sets() {
        let states = (0..40).map(|i| format!("s_{i}")).collect::<BTreeSet<_>>();
        let factors = states.iter().map(|s| alternatives(s)).collect::<Vec<_>>();
        let groups = independent(&factors, &states).unwrap();
        assert_eq!(groups.len(), 40);
        assert_eq!(
            groups.into_iter().flatten().collect::<BTreeSet<_>>(),
            states
        );
        let same = vec![alternatives("s_0"), alternatives("s_0")];
        assert!(independent(&same, &states).is_none());
    }
    #[test]
    fn cost_independent_product_builds_forty_disjunctions() {
        let mut source = String::new();
        for i in 0..40 {
            source.push_str(&format!("update fragment_{i}() {{\nchoose {{\naction {{\nnext {{ s_{i}' = 0 }}\n}}\naction {{\nnext {{ s_{i}' = 1 }}\n}}\n}}\n}}\n"));
        }
        let templates = parser::parse("factored.tal", &source)
            .unwrap()
            .into_iter()
            .map(|declaration| {
                let DeclKind::Update(parameters, body) = declaration.kind else {
                    panic!("update");
                };
                (declaration.name, (parameters, body))
            })
            .collect::<UpdateTemplates>();
        let states = (0..40).map(|i| format!("s_{i}")).collect::<BTreeSet<_>>();
        let next = Next {
            updates: vec![],
            authored_updates: vec![],
            fragments: (0..40)
                .map(|i| expression(&format!("fragment_{i}()")))
                .collect(),
            conditional: false,
        };
        let relation =
            relation_for_updates(&next, &states, &templates, &expression("s_0").span).unwrap();
        let text = crate::structure::expression_text(&relation);
        assert_eq!(text.matches(" || ").count(), 40);
        for state in &states {
            assert!(text.contains(&format!("({state})' == 0")));
            assert!(text.contains(&format!("({state})' == 1")));
        }
        assert!(templates.warnings.borrow().is_empty());
    }

    #[test]
    fn cost_dependent_product_warning_threshold() {
        for (count, expected) in [(9, false), (10, true)] {
            let source = "update fragment() {\nchoose {\naction {\nnext { s' = 0 }\n}\naction {\nnext { s' = 1 }\n}\n}\n}\n";
            let declarations = parser::parse("dependent.tal", source).unwrap();
            let DeclKind::Update(parameters, body) = &declarations[0].kind else {
                panic!("update");
            };
            let templates = [("fragment".into(), (parameters.clone(), body.clone()))]
                .into_iter()
                .collect::<UpdateTemplates>();
            *templates.owner.borrow_mut() = "combined".into();
            let next = Next {
                updates: vec![],
                authored_updates: vec![],
                fragments: (0..count).map(|_| expression("fragment()")).collect(),
                conditional: false,
            };
            relation_for_updates(
                &next,
                &BTreeSet::from(["s".into()]),
                &templates,
                &expression("s").span,
            )
            .unwrap();
            let warnings = templates.warnings.borrow();
            assert_eq!(warnings.len(), usize::from(expected));
            if expected {
                assert!(
                    warnings[0]
                        .message
                        .starts_with("mapped update combined expands into 1024 paths")
                );
            }
        }
    }
}
