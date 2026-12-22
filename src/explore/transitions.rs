use super::*;

pub fn has_step<'t, 'a: 't>(transitions: impl IntoIterator<Item = &'t Transition<'a>>) -> bool {
    transitions.into_iter().any(Transition::is_step)
}

impl<'a> Transition<'a> {
    pub fn action_name(&self, explorer: &Explorer<'a>) -> &'a str {
        explorer.symbol_names[self.action.0]
    }

    pub fn is_step(&self) -> bool {
        self.assertion.is_none()
    }

    pub fn fails_assert(&self, explorer: &Explorer<'a>, name: &str) -> bool {
        self.assertion
            .is_some_and(|assertion| explorer.model.assertions[assertion].name == name)
    }

    pub fn named_arguments<'b>(
        &'b self,
        explorer: &'b Explorer<'a>,
    ) -> impl Iterator<Item = (&'a str, &'b Value<'a>)> {
        self.arguments
            .iter()
            .map(|(name, value)| (explorer.symbol_names[name.0], value))
    }

    pub(crate) fn invokes_as(&self, explorer: &Explorer<'a>, action: &trace::Action) -> bool {
        self.instances.iter().any(|instance| {
            if explorer.symbol_names[instance.symbol.0] != action.name {
                return false;
            }
            let Some(DefinitionKind::Action { parameters, .. }) =
                explorer.definitions[instance.symbol.0]
            else {
                return false;
            };
            action.arguments.iter().all(|reported| {
                parameters
                    .iter()
                    .zip(&instance.arguments)
                    .any(|(name, value)| {
                        explorer.symbol_names[name.0] == reported.name
                            && trace::normalized_value(&trace_value(explorer, value))
                                == trace::normalized_value(&reported.value)
                    })
            })
        })
    }

    pub(super) fn label(&self) -> TransitionLabel<'a> {
        TransitionLabel {
            action: self.action,
            arguments: self.arguments.clone(),
            source: self.source.clone(),
            edge: self.edge.clone(),
            instances: self.instances.clone(),
        }
    }

    pub(super) fn estimated_bytes(&self, encoded: &EncodedState) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(encoded.allocated_bytes())
            .saturating_add(
                self.arguments.capacity() * std::mem::size_of::<(SymbolId, Value<'a>)>(),
            )
            .saturating_add(
                self.instances
                    .iter()
                    .map(|instance| {
                        instance.arguments.capacity() * std::mem::size_of::<Value<'a>>()
                    })
                    .sum::<usize>(),
            )
    }
}

impl<'a> TransitionLabel<'a> {
    pub(super) fn action_name(&self, explorer: &Explorer<'a>) -> &'a str {
        explorer.symbol_names[self.action.0]
    }

    pub(super) fn named_arguments<'b>(
        &'b self,
        explorer: &'b Explorer<'a>,
    ) -> impl Iterator<Item = (&'a str, &'b Value<'a>)> {
        self.arguments
            .iter()
            .map(|(name, value)| (explorer.symbol_names[name.0], value))
    }
}

pub(super) fn intern_label<'a>(
    transition: &Transition<'a>,
    labels: &mut Vec<TransitionLabel<'a>>,
    ids: &mut HashMap<TransitionLabel<'a>, u32>,
) -> u32 {
    let label = transition.label();
    *ids.entry(label).or_insert_with_key(|label| {
        let id = u32::try_from(labels.len()).expect("native transition label count exceeds u32");
        labels.push(label.clone());
        id
    })
}

pub(super) fn intern_label_memo<'a>(
    transition: &Transition<'a>,
    labels: &mut Vec<TransitionLabel<'a>>,
    ids: &mut HashMap<TransitionLabel<'a>, u32>,
    memo: &mut HashMap<u64, u32>,
) -> u32 {
    #[cfg(feature = "native")]
    let mut hasher = rustc_hash::FxHasher::default();
    #[cfg(not(feature = "native"))]
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    transition.action.0.hash(&mut hasher);
    Arc::as_ptr(&transition.source).hash(&mut hasher);
    Arc::as_ptr(&transition.edge).hash(&mut hasher);
    Arc::as_ptr(&transition.instances)
        .cast::<u8>()
        .hash(&mut hasher);
    for (symbol, value) in &transition.arguments {
        symbol.0.hash(&mut hasher);
        value.cache_identity().hash(&mut hasher);
    }
    let hash = hasher.finish();
    if let Some(id) = memo.get(&hash).copied()
        && labels
            .get(id as usize)
            .is_some_and(|label| same_label(label, transition))
    {
        return id;
    }
    let id = intern_label(transition, labels, ids);
    memo.insert(hash, id);
    id
}

fn same_label<'a>(label: &TransitionLabel<'a>, transition: &Transition<'a>) -> bool {
    label.action == transition.action
        && Arc::ptr_eq(&label.source, &transition.source)
        && Arc::ptr_eq(&label.edge, &transition.edge)
        && Arc::ptr_eq(&label.instances, &transition.instances)
        && label.arguments.len() == transition.arguments.len()
        && label
            .arguments
            .iter()
            .zip(&transition.arguments)
            .all(|(left, right)| {
                left.0 == right.0 && left.1.cache_identity() == right.1.cache_identity()
            })
}
