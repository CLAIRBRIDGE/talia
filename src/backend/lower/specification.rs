use super::*;

pub(super) fn lower_specification(
    c: &mut Lowering<'_>,
    source: &source::Model,
    definition: &source::Definition,
    apalache: bool,
    frame: SymbolId,
) -> (Vec<SymbolId>, TlaId, bool) {
    let source::DefinitionKind::Spec {
        init,
        step,
        fairness,
        constraints,
        action_constraints,
        view,
    } = &definition.kind
    else {
        unreachable!("specification dispatch")
    };

    let mut clauses = Vec::new();
    if !apalache {
        for fairness in fairness.clone() {
            let included = c.step_contains_fair_action(*step, &fairness);
            c.origin = fairness.origin;
            let name = c.name(fairness.target);
            let arguments = fairness
                .arguments
                .iter()
                .map(|argument| c.expression(*argument))
                .collect();
            let action = if fairness.arguments.is_empty() {
                name
            } else {
                c.node(tla::Kind::Call(name, arguments))
            };
            let action = if included {
                action
            } else {
                let step_action = c.name(*step);
                c.node(tla::Kind::And(vec![action, step_action]))
            };
            let strength = if fairness.strong {
                generated::Fairness::Strong
            } else {
                generated::Fairness::Weak
            };
            let fair_frame = if fairness.variables.is_empty() {
                c.name(frame)
            } else {
                let variables = fairness
                    .variables
                    .iter()
                    .map(|variable| c.name(*variable))
                    .collect();
                c.node(tla::Kind::Tuple(variables))
            };
            let mut clause = generated::constructor_fairness(c, &strength, fair_frame, action);
            for (binder, domain) in fairness.bounds.iter().rev() {
                let domain = c.expression(*domain);
                clause = c.all(*binder, domain, clause);
            }
            clauses.push(clause);
        }
    }
    let constraint_values = constraints
        .iter()
        .map(|constraint| c.name(*constraint))
        .collect::<Vec<_>>();
    if !constraint_values.is_empty() {
        let value = c.node(tla::Kind::And(constraint_values.clone()));
        let operator = c.special(
            &plan::constraint_operator(&source.symbol(definition.symbol).generated_name),
            Some(ValueType::Bool),
        );
        c.define(operator, vec![], value, false, false);
    }
    let action_constraint_values = action_constraints
        .iter()
        .map(|constraint| c.expression(*constraint))
        .collect::<Vec<_>>();
    if !action_constraint_values.is_empty() {
        let value = c.node(tla::Kind::And(action_constraint_values.clone()));
        let operator = c.special(
            &plan::action_constraint_operator(&source.symbol(definition.symbol).generated_name),
            Some(ValueType::Bool),
        );
        c.define(operator, vec![], value, false, false);
    }
    if let Some(view) = view {
        let value = c.name(*view);
        let operator = c.special(
            &plan::view_operator(&source.symbol(definition.symbol).generated_name),
            source.symbol(*view).ty.clone(),
        );
        c.define(operator, vec![], value, false, false);
    }
    let filtered_step = if c.apalache && (!constraint_values.is_empty() || c.stop_flag.is_some()) {
        let mut enabled = Vec::new();
        if let Some(flag) = c.stop_flag {
            let stopped = c.name(flag);
            enabled.push(c.not(stopped));
        }
        enabled.push(c.name(*step));
        enabled.extend(constraint_values.iter().copied());
        if let Some(flag) = c.stop_flag {
            let next = c.prime(flag);
            let value = if action_constraint_values.is_empty() {
                c.falsehood()
            } else {
                let allowed = c.node(tla::Kind::And(action_constraint_values.clone()));
                c.not(allowed)
            };
            enabled.push(c.equal(next, value));
        }
        let enabled = c.node(tla::Kind::And(enabled));
        let frame_value = c.name(frame);
        let mut unchanged = c.node(tla::Kind::Unary(tla::Unary::Unchanged, frame_value));
        if let Some(flag) = c.stop_flag {
            let next = c.prime(flag);
            let current = c.name(flag);
            let kept = c.equal(next, current);
            unchanged = c.node(tla::Kind::And(vec![unchanged, kept]));
        }
        let value = c.node(tla::Kind::Or(vec![enabled, unchanged]));
        let operator = c.special(
            &format!(
                "TaliaStep_{}",
                source.symbol(definition.symbol).generated_name
            ),
            Some(ValueType::Bool),
        );
        c.define(operator, vec![], value, false, false);
        operator
    } else {
        *step
    };
    if !apalache && !clauses.is_empty() {
        let fairness = c.node(tla::Kind::And(clauses.clone()));
        let name = c.special(
            &format!(
                "TaliaFairness_{}",
                source.symbol(definition.symbol).generated_name
            ),
            Some(ValueType::Bool),
        );
        c.define(name, vec![], fairness, false, false);
    }
    let clauses = c.list(clauses);
    (
        vec![],
        generated::constructor_spec(c, *init, filtered_step, frame, clauses),
        false,
    )
}
