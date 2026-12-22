use super::*;

pub type Ty = usize;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Var,
    Link(Ty),
    Generic(String),
    Int,
    Bool,
    String,
    Enum(String),
    Record(String),
    Parameterized(String, Vec<Ty>),
    Set(Ty),
    List(Ty),
    Map(Ty, Ty),
    Tuple(Vec<Ty>),
    Function(Vec<Ty>, Ty),
}

#[derive(Clone, Debug, Default)]
pub struct Types {
    pub nodes: Vec<Type>,
    pub(super) links_changed: Option<Vec<(Ty, Ty)>>,
}

impl Types {
    pub fn add(&mut self, t: Type) -> Ty {
        let id = self.nodes.len();
        self.nodes.push(t);
        id
    }
    pub fn fresh(&mut self) -> Ty {
        self.add(Type::Var)
    }
    pub fn root(&self, mut t: Ty) -> Ty {
        while let Type::Link(next) = self.nodes[t] {
            t = next;
        }
        t
    }
    pub(super) fn compress_links(&mut self) {
        for ty in 0..self.nodes.len() {
            self.compress_root(ty);
        }
    }
    fn compress_root(&mut self, mut ty: Ty) -> Ty {
        let root = self.root(ty);
        while let Type::Link(next) = self.nodes[ty] {
            self.nodes[ty] = Type::Link(root);
            ty = next;
        }
        root
    }

    pub(super) fn any_node(&self, ty: Ty, predicate: impl Fn(Ty, &Type) -> bool) -> bool {
        let mut pending = vec![ty];
        let mut seen = BTreeSet::new();
        while let Some(ty) = pending.pop() {
            let ty = self.root(ty);
            if !seen.insert(ty) {
                continue;
            }
            let node = &self.nodes[ty];
            if predicate(ty, node) {
                return true;
            }
            match node {
                Type::Set(value) | Type::List(value) => pending.push(*value),
                Type::Map(key, value) => {
                    pending.push(*value);
                    pending.push(*key);
                }
                Type::Tuple(values) | Type::Parameterized(_, values) => {
                    pending.extend(values.iter().rev().copied())
                }
                Type::Function(arguments, result) => {
                    pending.push(*result);
                    pending.extend(arguments.iter().rev().copied());
                }
                _ => {}
            }
        }
        false
    }
    pub fn get(&self, t: Ty) -> &Type {
        &self.nodes[self.root(t)]
    }
    pub fn show(&self, ty: Ty) -> String {
        enum Part<'a> {
            Type(Ty),
            Text(&'a str),
        }
        let mut stack = vec![Part::Type(ty)];
        let mut output = String::new();
        while let Some(part) = stack.pop() {
            let Part::Type(ty) = part else {
                if let Part::Text(text) = part {
                    output.push_str(text);
                }
                continue;
            };
            let mut next = Vec::new();
            match self.get(ty) {
                Type::Var => output.push_str("unresolved type"),
                Type::Generic(name) | Type::Enum(name) | Type::Record(name) => {
                    output.push_str(name)
                }
                Type::Int => output.push_str("Int"),
                Type::Bool => output.push_str("Bool"),
                Type::String => output.push_str("String"),
                Type::Set(value) | Type::List(value) => {
                    output.push_str(if matches!(self.get(ty), Type::Set(_)) {
                        "Set("
                    } else {
                        "List("
                    });
                    next.extend([Part::Type(*value), Part::Text(")")]);
                }
                Type::Map(key, value) => {
                    output.push_str("Map(");
                    next.extend([
                        Part::Type(*key),
                        Part::Text(", "),
                        Part::Type(*value),
                        Part::Text(")"),
                    ]);
                }
                Type::Tuple(values)
                | Type::Parameterized(_, values)
                | Type::Function(values, _) => {
                    match self.get(ty) {
                        Type::Parameterized(name, _) => output.push_str(name),
                        Type::Function(..) => output.push_str("fn"),
                        _ => {}
                    }
                    output.push('(');
                    for (index, value) in values.iter().enumerate() {
                        if index > 0 {
                            next.push(Part::Text(", "));
                        }
                        next.push(Part::Type(*value));
                    }
                    next.push(Part::Text(")"));
                    if let Type::Function(_, result) = self.get(ty) {
                        next.extend([Part::Text(" -> "), Part::Type(*result)]);
                    }
                }
                Type::Link(_) => unreachable!(),
            }
            stack.extend(next.into_iter().rev());
        }
        output
    }
    pub(super) fn occurs(&self, needle: Ty, t: Ty) -> bool {
        self.any_node(t, |ty, _| ty == needle)
    }
    fn link(&mut self, from: Ty, to: Ty) {
        self.nodes[from] = Type::Link(to);
        if let Some(changes) = &mut self.links_changed {
            changes.push((from, to));
        }
    }
    pub fn unify(&mut self, expected: Ty, found: Ty, span: &Span) -> Result<()> {
        self.unify_pair(expected, found, &mut BTreeSet::new())
            .map_err(|(expected, found)| self.incompatible_types(expected, found, span))
    }

    pub(super) fn unify_found_first(&mut self, found: Ty, expected: Ty, span: &Span) -> Result<()> {
        self.unify_pair(found, expected, &mut BTreeSet::new())
            .map_err(|(found, expected)| self.incompatible_types(expected, found, span))
    }

    fn incompatible_types(&self, expected: Ty, found: Ty, span: &Span) -> Diagnostic {
        span.error(format!(
            "incompatible types: {} and {}",
            self.show(expected),
            self.show(found)
        ))
    }

    fn unify_pair(
        &mut self,
        a: Ty,
        b: Ty,
        completed: &mut BTreeSet<(Ty, Ty)>,
    ) -> std::result::Result<(), (Ty, Ty)> {
        let (a, b) = (self.compress_root(a), self.compress_root(b));
        if a == b || completed.contains(&(a, b)) {
            return Ok(());
        }
        let (ta, tb) = (self.nodes[a].clone(), self.nodes[b].clone());
        match (ta, tb) {
            (Type::Var, _) if !self.occurs(a, b) => self.link(a, b),
            (_, Type::Var) if !self.occurs(b, a) => self.link(b, a),
            (Type::Generic(x), Type::Generic(y)) if x == y => self.link(b, a),
            (Type::Int, Type::Int) | (Type::Bool, Type::Bool) | (Type::String, Type::String) => {}
            (Type::Enum(x), Type::Enum(y)) if x == y => {}
            (Type::Record(x), Type::Record(y)) if x == y => {}
            (Type::Parameterized(x, left), Type::Parameterized(y, right))
                if x == y && left.len() == right.len() =>
            {
                for (left, right) in left.into_iter().zip(right) {
                    self.unify_pair(left, right, completed)?;
                }
            }
            (Type::Set(x), Type::Set(y)) => self.unify_pair(x, y, completed)?,
            (Type::List(x), Type::List(y)) => self.unify_pair(x, y, completed)?,
            (Type::Map(k, v), Type::Map(l, w)) => {
                self.unify_pair(k, l, completed)?;
                self.unify_pair(v, w, completed)?;
            }
            (Type::Tuple(left), Type::Tuple(right)) if left.len() == right.len() => {
                for (left, right) in left.into_iter().zip(right) {
                    self.unify_pair(left, right, completed)?;
                }
            }
            (Type::Function(x, r), Type::Function(y, s)) if x.len() == y.len() => {
                for (x, y) in x.into_iter().zip(y) {
                    self.unify_pair(x, y, completed)?;
                }
                self.unify_pair(r, s, completed)?;
            }
            _ => return Err((a, b)),
        }
        completed.insert((a, b));
        Ok(())
    }
    pub(super) fn complete(&self, t: Ty) -> bool {
        !self.any_node(t, |_, node| matches!(node, Type::Var))
    }

    pub(super) fn contains_generic(&self, t: Ty) -> bool {
        self.any_node(t, |_, node| matches!(node, Type::Generic(_)))
    }

    pub(super) fn contains_function(&self, t: Ty) -> bool {
        self.any_node(t, |_, node| matches!(node, Type::Function(..)))
    }

    pub(super) fn function_container(&self, t: Ty) -> Option<&'static str> {
        match self.get(t) {
            Type::Set(value) if self.contains_function(*value) => Some("set"),
            Type::Map(key, value)
                if self.contains_function(*key) || self.contains_function(*value) =>
            {
                Some("map")
            }
            Type::List(value) if self.contains_function(*value) => Some("list"),
            Type::Tuple(values) if values.iter().any(|value| self.contains_function(*value)) => {
                Some("tuple")
            }
            Type::Parameterized(_, arguments)
                if arguments
                    .iter()
                    .any(|argument| self.contains_function(*argument)) =>
            {
                Some("parameterized type")
            }
            _ => None,
        }
    }

    pub(super) fn instantiate(&mut self, ty: Ty, variables: &mut BTreeMap<String, Ty>) -> Ty {
        self.instantiate_nodes(ty, variables, &mut BTreeMap::new(), true)
            .0
    }
    pub(super) fn substitute(&mut self, ty: Ty, variables: &BTreeMap<String, Ty>) -> Ty {
        self.instantiate_nodes(ty, &mut variables.clone(), &mut BTreeMap::new(), false)
            .0
    }
    fn instantiate_nodes(
        &mut self,
        ty: Ty,
        variables: &mut BTreeMap<String, Ty>,
        memo: &mut BTreeMap<Ty, Ty>,
        fresh_variables: bool,
    ) -> (Ty, bool) {
        let ty = self.root(ty);
        if let Some(value) = memo.get(&ty) {
            return (*value, false);
        }
        let original = self.nodes[ty].clone();
        if let Type::Generic(name) = &original {
            let result = if fresh_variables {
                *variables
                    .entry(name.clone())
                    .or_insert_with(|| self.fresh())
            } else {
                variables.get(name).copied().unwrap_or(ty)
            };
            memo.insert(ty, result);
            return (result, false);
        }
        let mut fresh = false;
        let mut child = |value| {
            let (value, variable) = self.instantiate_nodes(value, variables, memo, fresh_variables);
            fresh |= variable;
            value
        };
        let node = match &original {
            Type::Var => {
                fresh = fresh_variables;
                Type::Var
            }
            Type::Set(value) => Type::Set(child(*value)),
            Type::List(value) => Type::List(child(*value)),
            Type::Map(key, value) => Type::Map(child(*key), child(*value)),
            Type::Tuple(values) => Type::Tuple(values.iter().map(|v| child(*v)).collect()),
            Type::Parameterized(name, values) => {
                Type::Parameterized(name.clone(), values.iter().map(|v| child(*v)).collect())
            }
            Type::Function(arguments, result) => Type::Function(
                arguments.iter().map(|v| child(*v)).collect(),
                child(*result),
            ),
            other => other.clone(),
        };
        let result = if !fresh && node == original {
            ty
        } else {
            self.add(node)
        };
        if !fresh {
            memo.insert(ty, result);
        }
        (result, fresh)
    }
}

#[cfg(test)]
mod cost_tests {
    use super::*;
    #[test]
    fn cost_type_link_chains_keep_the_original_representative() {
        let mut types = Types::default();
        for i in 0..20_000 {
            types.add(Type::Link(i + 1));
        }
        let root = types.add(Type::Int);
        types.compress_links();
        for ty in 0..root {
            assert_eq!(types.nodes[ty], Type::Link(root));
            assert_eq!(types.get(ty), &Type::Int);
        }
    }

    #[test]
    fn cost_shared_type_predicates_and_instantiation_visit_unique_nodes() {
        let mut types = Types::default();
        let mut root = types.add(Type::Int);
        for _ in 0..100 {
            root = types.add(Type::Tuple(vec![root, root]));
        }
        assert!(types.complete(root));
        assert!(!types.contains_generic(root));
        assert!(!types.contains_function(root));
        let count = types.nodes.len();
        assert_eq!(types.instantiate(root, &mut BTreeMap::new()), root);
        assert_eq!(types.nodes.len(), count);
        let variable = types.fresh();
        let tuple = types.add(Type::Tuple(vec![variable, variable]));
        let instantiated = types.instantiate(tuple, &mut BTreeMap::new());
        let Type::Tuple(fields) = types.get(instantiated) else {
            panic!("tuple");
        };
        assert_ne!(fields[0], fields[1]);
    }
}

#[cfg(test)]
#[path = "type_diamond_tests.rs"]
mod diamond_tests;
