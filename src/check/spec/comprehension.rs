use super::*;

type Visit<'a> = dyn FnMut(
        &ConstantEnv,
        &[ConstantValue],
        &mut BTreeSet<String>,
    ) -> std::result::Result<(), ConstantError>
    + 'a;

pub(super) fn constant_environments(
    binders: &[Binder],
    evaluator: &ConstantEvaluator<'_>,
    outer: &ConstantEnv,
    active: &mut BTreeSet<String>,
    list: bool,
    bind_pattern_name: bool,
    visit: &mut Visit<'_>,
) -> std::result::Result<(), ConstantError> {
    let walk = Product {
        binders,
        evaluator,
        list,
        bind_pattern_name,
    };
    let mut environment = outer.clone();
    for depth in 0..binders.len() {
        walk.walk(
            0,
            depth,
            &mut environment,
            &mut Vec::new(),
            active,
            &mut |inner, _, active| walk.domain(depth, inner, active).map(|_| ()),
        )?;
    }
    walk.walk(
        0,
        binders.len(),
        &mut environment,
        &mut Vec::new(),
        active,
        visit,
    )
}

struct Product<'a, 'm> {
    binders: &'a [Binder],
    evaluator: &'a ConstantEvaluator<'m>,
    list: bool,
    bind_pattern_name: bool,
}

impl Product<'_, '_> {
    fn domain(
        &self,
        depth: usize,
        environment: &ConstantEnv,
        active: &mut BTreeSet<String>,
    ) -> std::result::Result<Vec<ConstantValue>, ConstantError> {
        let value = constant_value(
            &self.binders[depth].domain,
            self.evaluator,
            environment,
            active,
        )?;
        if self.list {
            let ConstantValue::List(values) = value else {
                return Err(ConstantError::Unknown);
            };
            Ok(values)
        } else {
            Ok(constant_set(value)?.into_iter().collect())
        }
    }

    fn walk(
        &self,
        depth: usize,
        stop: usize,
        environment: &mut ConstantEnv,
        selected: &mut Vec<ConstantValue>,
        active: &mut BTreeSet<String>,
        visit: &mut Visit<'_>,
    ) -> std::result::Result<(), ConstantError> {
        if depth == stop {
            return visit(environment, selected, active);
        }
        let binder = &self.binders[depth];
        for item in self.domain(depth, environment, active)? {
            let mut delta = ConstantEnv::new();
            if binder.pattern.is_none() || self.bind_pattern_name {
                delta.insert(binder.name.clone(), Some(item.clone()));
            }
            if let Some(pattern) = &binder.pattern {
                let Some(bindings) = constant_pattern_environment(pattern, &item, &delta) else {
                    continue;
                };
                delta = bindings;
            }
            let undo = delta
                .into_iter()
                .map(|(name, value)| {
                    let previous = environment.insert(name.clone(), value);
                    (name, previous)
                })
                .collect::<Vec<_>>();
            selected.push(item);
            let result = self.walk(depth + 1, stop, environment, selected, active, visit);
            selected.pop();
            for (name, previous) in undo {
                if let Some(value) = previous {
                    environment.insert(name, value);
                } else {
                    environment.remove(&name);
                }
            }
            result?;
        }
        Ok(())
    }
}
