use super::*;

impl Checker<'_> {
    pub(super) fn validate_recursive_types(&self, decls: &[Decl]) -> Result<()> {
        let mut finished = BTreeSet::new();
        for d in decls {
            let parameter = self.model.names.display(&d.name).strip_suffix("$param");
            let declared = match d.kind {
                DeclKind::Param(_)
                | DeclKind::Const(..)
                | DeclKind::Derived(_)
                | DeclKind::State { .. }
                | DeclKind::Action(..)
                | DeclKind::Update(..)
                | DeclKind::Branch(..) => true,
                DeclKind::Fn(..) => d.synthetic_eval && parameter.is_some(),
                _ => false,
            };
            if declared
                && let Some(record) = self.recursive_record(
                    self.model.globals[&d.name],
                    &mut Vec::new(),
                    &mut finished,
                )
            {
                let name = parameter.unwrap_or(&d.name);
                return Err(d.span.error(format!(
                    "the type of {name} contains the record {record}, which contains itself; a declared value cannot have a recursive type"
                )));
            }
        }
        Ok(())
    }

    pub(super) fn recursive_record(
        &self,
        ty: Ty,
        path: &mut Vec<String>,
        finished: &mut BTreeSet<String>,
    ) -> Option<String> {
        let ty = self.model.types.root(ty);
        match self.model.types.get(ty) {
            Type::Set(value) | Type::List(value) => self.recursive_record(*value, path, finished),
            Type::Map(key, value) => self
                .recursive_record(*key, path, finished)
                .or_else(|| self.recursive_record(*value, path, finished)),
            Type::Tuple(values) | Type::Parameterized(_, values) => values
                .iter()
                .find_map(|value| self.recursive_record(*value, path, finished)),
            Type::Function(arguments, result) => arguments
                .iter()
                .chain(std::iter::once(result))
                .find_map(|value| self.recursive_record(*value, path, finished)),
            Type::Record(name) => {
                if path.contains(name) {
                    return Some(name.clone());
                }
                if finished.contains(name) {
                    return None;
                }
                path.push(name.clone());
                let found = self.model.records[name]
                    .constructors
                    .values()
                    .flatten()
                    .find_map(|(_, field)| self.recursive_record(*field, path, finished));
                path.pop();
                if found.is_none() {
                    finished.insert(name.clone());
                }
                found
            }
            _ => None,
        }
    }
}
