use super::*;

pub(super) struct UpdateTemplates {
    entries: BTreeMap<String, (Vec<Param>, Vec<Stmt>)>,
    paths: std::cell::RefCell<BTreeMap<(String, String), UpdatePaths>>,
    pub(super) owner: std::cell::RefCell<String>,
    pub(super) warnings: std::cell::RefCell<Vec<crate::check::CheckWarning>>,
}
impl FromIterator<(String, (Vec<Param>, Vec<Stmt>))> for UpdateTemplates {
    fn from_iter<T: IntoIterator<Item = (String, (Vec<Param>, Vec<Stmt>))>>(items: T) -> Self {
        Self {
            entries: items.into_iter().collect(),
            paths: Default::default(),
            owner: Default::default(),
            warnings: Default::default(),
        }
    }
}
impl std::ops::Deref for UpdateTemplates {
    type Target = BTreeMap<String, (Vec<Param>, Vec<Stmt>)>;
    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

#[derive(Clone, Default)]
pub(super) struct MappedUpdatePath {
    pub(super) bindings: Vec<(String, Expr)>,
    pub(super) conditions: Vec<Expr>,
    pub(super) binders: Vec<(String, Option<Pattern>, Expr, Span)>,
    pub(super) updates: Vec<Update>,
}

#[derive(Clone)]
pub(super) enum UpdatePaths {
    Leaf(std::rc::Rc<MappedUpdatePath>),
    Product(std::rc::Rc<UpdatePaths>, std::rc::Rc<UpdatePaths>),
    Alternatives(Vec<UpdatePaths>),
}

impl UpdatePaths {
    pub(super) fn one(path: MappedUpdatePath) -> Self {
        Self::Leaf(std::rc::Rc::new(path))
    }

    pub(super) fn count(&self) -> u128 {
        fn count(paths: &UpdatePaths, cache: &mut BTreeMap<usize, u128>) -> u128 {
            let key = std::ptr::from_ref(paths) as usize;
            if let Some(count) = cache.get(&key) {
                return *count;
            }
            let result = match paths {
                UpdatePaths::Leaf(_) => 1,
                UpdatePaths::Product(a, b) => count(a, cache).saturating_mul(count(b, cache)),
                UpdatePaths::Alternatives(paths) => paths
                    .iter()
                    .fold(0u128, |n, path| n.saturating_add(count(path, cache))),
            };
            cache.insert(key, result);
            result
        }
        count(self, &mut BTreeMap::new())
    }
    pub(super) fn leaves(&self, visit: &mut impl FnMut(&MappedUpdatePath)) {
        match self {
            Self::Leaf(path) => visit(path),
            Self::Product(a, b) => {
                a.leaves(visit);
                b.leaves(visit);
            }
            Self::Alternatives(paths) => {
                for path in paths {
                    path.leaves(visit);
                }
            }
        }
    }
    pub(super) fn iter(&self) -> Box<dyn Iterator<Item = Vec<&MappedUpdatePath>> + '_> {
        match self {
            Self::Leaf(path) => Box::new(std::iter::once(vec![path.as_ref()])),
            Self::Alternatives(paths) => Box::new(paths.iter().flat_map(Self::iter)),
            Self::Product(left, right) => Box::new(left.iter().flat_map(move |left| {
                right.iter().map(move |right| {
                    let mut parts = left.clone();
                    parts.extend(right);
                    parts
                })
            })),
        }
    }
}

pub(super) fn combine_update_paths(left: UpdatePaths, right: UpdatePaths) -> UpdatePaths {
    UpdatePaths::Product(std::rc::Rc::new(left), std::rc::Rc::new(right))
}

pub(super) fn mapped_update_paths(
    statements: &[Stmt],
    templates: &UpdateTemplates,
) -> Result<UpdatePaths> {
    let mut bindings = Vec::new();
    let mut conditions = Vec::new();
    for statement in statements {
        match &statement.kind {
            StmtKind::Let(name, value) => bindings.push((name.clone(), value.clone())),
            StmtKind::Require(value) => conditions.push(value.clone()),
            StmtKind::Assert { .. } => {}
            StmtKind::Next(next) => {
                let mut paths = UpdatePaths::one(MappedUpdatePath {
                    bindings: bindings.clone(),
                    conditions: conditions.clone(),
                    updates: next.updates.clone(),
                    ..MappedUpdatePath::default()
                });
                for fragment in &next.fragments {
                    let fragments = fragment_update_paths(fragment, templates)?;
                    paths = combine_update_paths(paths, fragments);
                }
                return Ok(paths);
            }
            StmtKind::Write(update) => {
                return Ok(UpdatePaths::one(MappedUpdatePath {
                    bindings,
                    conditions,
                    updates: vec![update.clone()],
                    ..MappedUpdatePath::default()
                }));
            }
            StmtKind::Inline(body) => {
                let prefix = UpdatePaths::one(MappedUpdatePath {
                    bindings,
                    conditions,
                    ..MappedUpdatePath::default()
                });
                return Ok(combine_update_paths(
                    prefix,
                    mapped_update_paths(body, templates)?,
                ));
            }
            StmtKind::Choose { binder: None, body } => {
                let prefix = UpdatePaths::one(MappedUpdatePath {
                    bindings,
                    conditions,
                    ..MappedUpdatePath::default()
                });
                let mut alternatives = Vec::new();
                for alternative in body {
                    alternatives.push(mapped_update_paths(
                        std::slice::from_ref(alternative),
                        templates,
                    )?);
                }
                return Ok(combine_update_paths(
                    prefix,
                    UpdatePaths::Alternatives(alternatives),
                ));
            }
            StmtKind::Choose {
                binder: Some((name, pattern, domain, _)),
                body,
            } => {
                let prefix = UpdatePaths::one(MappedUpdatePath {
                    bindings,
                    conditions,
                    ..MappedUpdatePath::default()
                });
                let paths = combine_update_paths(prefix, mapped_update_paths(body, templates)?);
                let binder = UpdatePaths::one(MappedUpdatePath {
                    binders: vec![(
                        name.clone(),
                        pattern.clone(),
                        domain.clone(),
                        statement.span.clone(),
                    )],
                    ..MappedUpdatePath::default()
                });
                return Ok(combine_update_paths(binder, paths));
            }
            StmtKind::Invoke(invocation) => {
                let prefix = UpdatePaths::one(MappedUpdatePath {
                    bindings,
                    conditions,
                    ..MappedUpdatePath::default()
                });
                return Ok(combine_update_paths(
                    prefix,
                    fragment_update_paths(invocation, templates)?,
                ));
            }
            StmtKind::Init(_) => {
                return Err(statement.span.error(
                    "internal error: unexpected init assignment in a mapped abstract update",
                ));
            }
        }
    }
    Ok(UpdatePaths::Alternatives(Vec::new()))
}

pub(super) fn fragment_update_paths(
    fragment: &Expr,
    templates: &UpdateTemplates,
) -> Result<UpdatePaths> {
    let ExprKind::Call(callee, arguments) = &fragment.kind else {
        return Err(fragment
            .span
            .error("internal error: an update fragment must be a named call"));
    };
    let ExprKind::Name(name) = &callee.kind else {
        return Err(fragment
            .span
            .error("internal error: an update fragment must be a named call"));
    };
    let Some((parameters, statements)) = templates.get(name) else {
        return Err(fragment
            .span
            .error(format!("internal error: unknown abstract update {name}")));
    };
    let key = (name.clone(), format!("{arguments:?}"));
    if let Some(paths) = templates.paths.borrow().get(&key) {
        return Ok(paths.clone());
    }
    let environment = Environment {
        globals: SymbolScope::new(),
        namespaces: BTreeMap::new(),
        instances: BTreeMap::new(),
        hidden: None,
        star_built_ins: BTreeMap::new(),
    };
    let mut rewrite = Rewriter {
        environment: &environment,
        locals: LocalNames::default(),
        type_variables: BTreeSet::new(),
        values: &parameters
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| (parameter.name.clone(), argument.clone()))
            .collect(),
        types: &BTreeMap::new(),
        current_index: None,
        lift: &IndexLift::default(),
        write_target: false,
        initial_write: false,
        fairness_target: false,
        value_names: None,
    };
    let mut statements = statements.clone();
    rewrite.statements(&mut statements)?;
    let paths = mapped_update_paths(&statements, templates)?;
    templates.paths.borrow_mut().insert(key, paths.clone());
    Ok(paths)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dag_mapped_cartesian_products_are_lazy_and_ordered() {
        let mut paths = UpdatePaths::one(MappedUpdatePath::default());
        for i in 0..40 {
            let alternatives = (0..2)
                .map(|choice| {
                    let value =
                        parser::parse_expression("product.tal", &choice.to_string()).unwrap();
                    UpdatePaths::one(MappedUpdatePath {
                        bindings: vec![(format!("b_{i}"), value)],
                        ..MappedUpdatePath::default()
                    })
                })
                .collect();
            paths = combine_update_paths(paths, UpdatePaths::Alternatives(alternatives));
        }
        let first = paths
            .iter()
            .take(3)
            .map(|parts| {
                parts
                    .iter()
                    .flat_map(|part| &part.bindings)
                    .map(|(_, value)| {
                        let ExprKind::Int(value) = &value.kind else {
                            panic!("integer");
                        };
                        value.clone()
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        assert_eq!(first[0], vec!["0"; 40]);
        assert_eq!(&first[1][38..], &["0", "1"]);
        assert_eq!(&first[2][38..], &["1", "0"]);
    }
}
