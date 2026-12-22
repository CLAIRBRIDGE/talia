use super::*;

fn has_range(annotation: &TypeSyntax) -> bool {
    annotation.range.is_some() || annotation.args.iter().any(has_range)
}

fn range_text(annotation: &TypeSyntax) -> String {
    match &annotation.range {
        Some(bounds) => format!(
            "the range {}..{}",
            crate::structure::expression_text(&bounds.0),
            crate::structure::expression_text(&bounds.1)
        ),
        None => "a type with a range".into(),
    }
}

pub(in crate::modules) struct Owner<'a> {
    pub(in crate::modules) declarations: &'a [Decl],
    pub(in crate::modules) instances: Vec<(&'a InstancePlan, &'a [Decl])>,
}

struct Place {
    root: String,
    keys: Option<String>,
    annotation: Option<TypeSyntax>,
    element: bool,
}

fn reads_index(value: &Expr, index: &str) -> bool {
    let mut found = false;
    crate::check::scoped::walk_expr(
        value,
        &mut crate::check::scoped::Bound::default(),
        &mut |part, bound| {
            found |= crate::check::scoped::free_name(part, bound) == Some(index);
            !found
        },
    );
    found
}

fn keys_text(domain: &Expr, plan: Option<&InstancePlan>) -> Option<String> {
    let arguments = plan.map_or(&[][..], |plan| plan.parsed.arguments.as_slice());
    let values = arguments.iter().cloned().collect::<BTreeMap<_, _>>();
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
        values: &values,
        types: &BTreeMap::new(),
        current_index: None,
        lift: &IndexLift::default(),
        write_target: false,
        initial_write: false,
        fairness_target: false,
        value_names: None,
    };
    let mut domain = domain.clone();
    rewrite.expr(&mut domain).ok()?;
    if let Some((index, _)) = plan.and_then(|plan| plan.parsed.index.as_ref())
        && reads_index(&domain, index)
    {
        return None;
    }
    Some(crate::structure::expression_text(domain.unparenthesized()))
}

impl Owner<'_> {
    fn fixed_key(&self, plan: &InstancePlan, key: &Expr) -> bool {
        match &key.unparenthesized().kind {
            ExprKind::Int(_) => true,
            ExprKind::Name(name) => {
                plan.parsed
                    .index
                    .as_ref()
                    .is_some_and(|(index, _)| index == name)
                    || self
                        .declarations
                        .iter()
                        .any(|declaration| match &declaration.kind {
                            DeclKind::Param(_) | DeclKind::Const(..) => &declaration.name == name,
                            DeclKind::Enum(constructors) => constructors.contains(name),
                            _ => false,
                        })
            }
            _ => false,
        }
    }

    fn place(&self, plan: &InstancePlan, value: &Expr) -> Option<Place> {
        let mut path = instance_path(value)?;
        if path.members.is_empty()
            && plan
                .parsed
                .index
                .as_ref()
                .is_some_and(|(index, _)| index == &path.instance)
        {
            return None;
        }
        if let Some((instance, member)) = path.instance.clone().split_once('.') {
            if !path.members.is_empty() {
                return None;
            }
            path.instance = instance.to_string();
            path.members = member.split('.').map(str::to_string).collect();
            for (depth, _) in &mut path.indices {
                *depth = path.members.len();
            }
        }
        if path
            .indices
            .iter()
            .any(|(_, key)| !self.fixed_key(plan, key))
        {
            return None;
        }
        let state_keys = path
            .indices
            .iter()
            .filter(|(depth, _)| *depth == path.members.len())
            .count();
        let instance_keys = path.indices.len() - state_keys;
        let state = |declarations: &[Decl], name: &str, instance: Option<&InstancePlan>| {
            declarations
                .iter()
                .find_map(|declaration| match &declaration.kind {
                    DeclKind::State { domain, annotation } if declaration.name == name => {
                        let keys = match domain {
                            Some(domain) => Some(keys_text(domain, instance)?),
                            None => None,
                        };
                        Some((keys, annotation.clone()))
                    }
                    _ => None,
                })
        };
        let (root, (keys, annotation)) = if path.members.is_empty() {
            let found = state(self.declarations, &path.instance, None)?;
            (path.instance.clone(), found)
        } else {
            let (instance, declarations) = self
                .instances
                .iter()
                .find(|(instance, _)| instance.parsed.name == path.instance)?;
            if instance_keys != usize::from(instance.parsed.index.is_some())
                || path
                    .indices
                    .iter()
                    .any(|(depth, _)| *depth != 0 && *depth != path.members.len())
            {
                return None;
            }
            let symbol = instance.reference.members.get(&path.member())?;
            if !instance.reference.states.contains(&symbol.generated) {
                return None;
            }
            let name = instance
                .symbols
                .iter()
                .find(|(_, other)| other.generated == symbol.generated)
                .map(|(name, _)| name)?;
            let found = state(declarations, name, Some(*instance))?;
            (format!("{}.{}", path.instance, path.member()), found)
        };
        if state_keys > usize::from(keys.is_some()) {
            return None;
        }
        Some(Place {
            root,
            keys,
            annotation,
            element: state_keys == 1,
        })
    }
}

pub(super) fn mapping_form(
    plan: &InstancePlan,
    owner: &Owner,
    template: &[Decl],
) -> Option<Refusal> {
    let text = crate::structure::expression_text;
    let mut taken = BTreeMap::<String, String>::new();
    for declaration in template {
        let DeclKind::State {
            domain: abstract_domain,
            ..
        } = &declaration.kind
        else {
            continue;
        };
        let state = plan
            .template_names
            .as_ref()
            .map_or(declaration.name.as_str(), |names| {
                names.display(&declaration.name)
            });
        let explicit = plan
            .parsed
            .mappings
            .iter()
            .find(|(name, _)| name == state || name == &declaration.name)
            .map(|(_, value)| value);
        let mapping = format!("{state} = {}", explicit.map_or(state.to_string(), text));
        let same_name = Expr {
            kind: ExprKind::Name(state.to_string()),
            span: declaration.span.clone(),
        };
        let Some(place) = owner.place(plan, explicit.unwrap_or(&same_name)) else {
            return Some(Refusal::new(
                format!(
                    "the mapping {mapping} does not reach each next value of {state} (Talia cannot prove that it does)"
                ),
                &format!("write {state} = <a state>"),
            ));
        };
        let root = &place.root;
        if let Some(other) = taken.insert(root.clone(), mapping.clone()) {
            return Some(Refusal::new(
                format!(
                    "the mappings {other} and {mapping} read the same state {root}, so they do not reach each next value of the two (Talia cannot prove that they do)"
                ),
                "map each state to its own state",
            ));
        }
        if let Some(annotation) = place
            .annotation
            .as_ref()
            .filter(|annotation| has_range(annotation))
        {
            return Some(Refusal::new(
                format!(
                    "the mapping {mapping} does not reach each next value of {state}: {root} has {} (Talia cannot prove that {root} holds each value of {state})",
                    range_text(annotation)
                ),
                &format!("give {root} a type with no range"),
            ));
        }
        if let (false, Some(keys)) = (place.element, &place.keys) {
            let same = abstract_domain
                .as_ref()
                .and_then(|domain| keys_text(domain, Some(plan)))
                .is_some_and(|other| &other == keys);
            if !same {
                return Some(Refusal::new(
                    format!(
                        "the mapping {mapping} does not reach each next value of {state}: {root} has one value for each key of {keys} (Talia cannot prove that {state} has the same keys)"
                    ),
                    "",
                ));
            }
        }
    }
    None
}
