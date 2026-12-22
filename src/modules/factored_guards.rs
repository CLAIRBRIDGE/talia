use super::*;

pub(super) fn next_factors(next: &Next, templates: &UpdateTemplates) -> Result<Vec<UpdatePaths>> {
    let mut factors = vec![UpdatePaths::one(MappedUpdatePath {
        updates: next.updates.clone(),
        ..MappedUpdatePath::default()
    })];
    for fragment in &next.fragments {
        factors.push(fragment_update_paths(fragment, templates)?);
    }
    Ok(factors)
}

pub(super) fn path_count(factors: &[UpdatePaths]) -> u128 {
    factors
        .iter()
        .fold(1u128, |count, paths| count.saturating_mul(paths.count()))
}

pub(super) fn independent_writes(factors: &[UpdatePaths]) -> Option<Vec<BTreeSet<String>>> {
    let mut states = BTreeSet::new();
    for paths in factors {
        paths.leaves(&mut |path| {
            for update in &path.updates {
                if let Some(root) = state_root(&update.target) {
                    states.insert(root.to_owned());
                }
            }
        });
    }
    super::factored_relations::independent(factors, &states)
}

fn updates_of<'a>(parts: &[&'a MappedUpdatePath]) -> Vec<&'a Update> {
    parts.iter().flat_map(|path| &path.updates).collect()
}

pub(super) fn factored_next_values(
    factors: &[UpdatePaths],
    writes: &[BTreeSet<String>],
    next_values: &[(String, Param)],
    span: &Span,
) -> Result<Expr> {
    let same = |state: &str, parameter: &Param, written: &[&Update]| -> Result<Expr> {
        let wanted = Expr {
            kind: ExprKind::Name(parameter.name.clone()),
            span: frame_span(span, state, 5),
        };
        Ok(binary_expr(
            "==",
            updated_state(state, written, span)?,
            wanted,
            &frame_span(span, state, 6),
        ))
    };
    let mut clauses = Vec::new();
    for (factor, written_states) in factors.iter().zip(writes) {
        clauses.push(paths_relation(factor, span, |parts| {
            let written = updates_of(parts);
            let values = next_values
                .iter()
                .filter(|(state, _)| written_states.contains(state))
                .map(|(state, parameter)| same(state, parameter, &written))
                .collect::<Result<Vec<_>>>()?;
            Ok(combine_relations("&&", values, span))
        })?);
    }
    for (state, parameter) in next_values {
        if !writes.iter().any(|written| written.contains(state)) {
            clauses.push(same(state, parameter, &[])?);
        }
    }
    Ok(combine_relations("&&", clauses, span))
}

pub(super) fn factored_frame_change(
    factors: &[UpdatePaths],
    frame: &BTreeSet<String>,
    span: &Span,
) -> Result<Expr> {
    let mut taken = Vec::new();
    let mut changed = Vec::new();
    for factor in factors {
        taken.push(paths_relation(factor, span, |_| Ok(bool_expr(true, span)))?);
        changed.push(paths_relation(factor, span, |parts| {
            frame_change_of_path(&updates_of(parts), frame, span)
        })?);
    }
    Ok(combine_relations(
        "&&",
        vec![
            combine_relations("&&", taken, span),
            combine_relations("||", changed, span),
        ],
        span,
    ))
}

pub(super) fn frame_change_of_path(
    written: &[&Update],
    frame: &BTreeSet<String>,
    span: &Span,
) -> Result<Expr> {
    let roots = written
        .iter()
        .filter_map(|update| state_root(&update.target))
        .filter(|root| frame.contains(*root))
        .map(str::to_string)
        .collect::<BTreeSet<_>>();
    let changes = roots
        .into_iter()
        .map(|root| {
            let after = updated_state(&root, written, span)?;
            let change = frame_span(span, &root, 2);
            let before = Expr {
                span: frame_span(span, &root, 1),
                kind: ExprKind::Name(root),
            };
            Ok(binary_expr("!=", after, before, &change))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(combine_relations("||", changes, span))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cost_forty_independent_fragments_give_small_exact_guards() {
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
        let fragment =
            |i: usize| parser::parse_expression("factors.tal", &format!("fragment_{i}()")).unwrap();
        let next = Next {
            updates: vec![],
            authored_updates: vec![],
            fragments: (0..40).map(fragment).collect(),
            conditional: false,
        };
        let span = fragment(0).span.clone();
        let change = frame_change_for_updates(&next, &states, &templates, None, &span).unwrap();
        let text = crate::structure::expression_text(&change);
        assert_eq!(text.matches(" != ").count(), 80, "{text}");
        let accepts = StepAccepts {
            name: "accepts",
            index: None,
            states: &states,
            takes_action: true,
        };
        let with_step =
            frame_change_for_updates(&next, &states, &templates, Some(&accepts), &span).unwrap();
        assert_eq!(crate::structure::expression_text(&with_step), text);
        let next_values = states
            .iter()
            .map(|state| {
                let parameter = Param {
                    name: format!("wanted_{state}"),
                    annotation: None,
                    span: span.clone(),
                };
                (state.clone(), parameter)
            })
            .collect::<Vec<_>>();
        let reaches = next_values_for_updates(&next, &next_values, &templates, &span).unwrap();
        let text = crate::structure::expression_text(&reaches);
        assert_eq!(text.matches(" == wanted_s_").count(), 80, "{text}");
        assert!(templates.warnings.borrow().is_empty());
    }
}
