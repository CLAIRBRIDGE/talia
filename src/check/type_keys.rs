use super::symmetry::visit::visit_declaration;
use super::*;

#[derive(Clone, Debug, Default)]
pub(super) struct SourceTypes {
    types: BTreeMap<Span, Ty>,
    replaced: Vec<(Span, Ty)>,
}

impl SourceTypes {
    pub(super) fn insert(&mut self, span: Span, ty: Ty) {
        if let Some(earlier) = self.types.insert(span.clone(), ty)
            && earlier != ty
        {
            self.replaced.push((span, earlier));
        }
    }

    pub(super) fn get(&self, span: &Span) -> Option<&Ty> {
        self.types.get(span)
    }
}

fn same_type(types: &Types, left: Ty, right: Ty) -> bool {
    let (left, right) = (types.root(left), types.root(right));
    if left == right {
        return true;
    }
    let all = |left: &[Ty], right: &[Ty]| {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(left, right)| same_type(types, *left, *right))
    };
    match (types.get(left), types.get(right)) {
        (Type::Var, _) | (_, Type::Var) => true,
        (Type::Set(left), Type::Set(right)) | (Type::List(left), Type::List(right)) => {
            same_type(types, *left, *right)
        }
        (Type::Map(left_key, left), Type::Map(right_key, right)) => {
            same_type(types, *left_key, *right_key) && same_type(types, *left, *right)
        }
        (Type::Tuple(left), Type::Tuple(right)) => all(left, right),
        (Type::Function(left, left_result), Type::Function(right, right_result)) => {
            all(left, right) && same_type(types, *left_result, *right_result)
        }
        (Type::Parameterized(left_name, left), Type::Parameterized(right_name, right)) => {
            left_name == right_name && all(left, right)
        }
        (left, right) => left == right,
    }
}

fn nodes_at(model: &Checked, key: &Span) -> Vec<String> {
    let mut nodes = BTreeSet::new();
    for declaration in &model.declarations {
        visit_declaration(declaration, &mut |expression| {
            if expression.span == *key {
                nodes.insert(format!(
                    "`{}` in {}",
                    crate::structure::expression_text(expression),
                    declaration.name
                ));
            }
        });
    }
    nodes.into_iter().collect()
}

pub(super) fn verify(model: &Checked) -> Result<()> {
    let table = &model.source_types;
    for (key, earlier) in &table.replaced {
        let later = table.types[key];
        if same_type(&model.types, *earlier, later) {
            continue;
        }
        let nodes = nodes_at(model, key);
        return Err(key.error(format!(
            "compiler fault: one type key holds {} and {}; nodes at this key: {}. Please report this",
            model.types.show(*earlier),
            model.types.show(later),
            if nodes.is_empty() {
                "none left after normalization".to_string()
            } else {
                nodes.join(", ")
            },
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
