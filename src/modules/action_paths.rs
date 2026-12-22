use super::*;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ActionPath {
    pub instances: Vec<PathInstance>,
    pub action: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PathInstance {
    pub name: String,
    pub index: Option<PathIndex>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PathIndex {
    pub authored: String,
    pub lifted: Option<String>,
}

impl ActionPath {
    pub(crate) fn indices(&self) -> impl Iterator<Item = &PathIndex> {
        self.instances
            .iter()
            .filter_map(|instance| instance.index.as_ref())
    }
}

impl NameTable {
    pub(super) fn record_action_path(
        &mut self,
        generated: String,
        instance: &str,
        index: Option<&str>,
        inner: Option<&ActionPath>,
        authored: &str,
    ) {
        let mut instances = vec![PathInstance {
            name: instance.to_string(),
            index: index.map(|authored| PathIndex {
                authored: authored.to_string(),
                lifted: None,
            }),
        }];
        let action = match inner {
            Some(inner) => {
                instances.extend(inner.instances.iter().cloned());
                inner.action.clone()
            }
            None => authored.to_string(),
        };
        self.action_paths
            .insert(generated, ActionPath { instances, action });
    }

    pub(super) fn record_lifted_index(&mut self, generated: &str, lifted: &str) {
        if let Some(index) = self
            .action_paths
            .get_mut(generated)
            .and_then(|path| path.instances.first_mut())
            .and_then(|instance| instance.index.as_mut())
        {
            index.lifted = Some(lifted.to_string());
        }
    }

    pub(crate) fn action_path(&self, generated: &str) -> Option<&ActionPath> {
        self.action_paths.get(generated)
    }

    pub(crate) fn record_action_parameters(&mut self, declarations: &[Decl]) {
        for declaration in declarations {
            let count = match &declaration.kind {
                DeclKind::Action(parameters, _)
                | DeclKind::Update(parameters, _)
                | DeclKind::Branch(parameters, _) => parameters.len(),
                DeclKind::Init(_) | DeclKind::Step(_) => 0,
                _ => continue,
            };
            self.action_parameters
                .insert(declaration.name.clone(), count);
        }
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn action_parameter_count(&self, generated: &str) -> Option<usize> {
        self.action_parameters.get(generated).copied()
    }
}
