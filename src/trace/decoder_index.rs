use super::*;

#[derive(Default)]
pub(super) struct MetadataIndex {
    pub generated: BTreeMap<String, usize>,
    pub names: BTreeMap<String, usize>,
    pub writes: BTreeMap<BTreeSet<String>, Vec<usize>>,
    pub mappings: BTreeMap<usize, usize>,
    pub declarations: BTreeMap<String, usize>,
}
impl MetadataIndex {
    pub(super) fn new(actions: &[ActionMeta], build: &Build) -> Self {
        let mut index = Self::default();
        for (position, action) in actions
            .iter()
            .enumerate()
            .filter(|(_, action)| !action.group)
        {
            index
                .generated
                .entry(action.generated.clone())
                .or_insert(position);
            index.names.entry(action.name.clone()).or_insert(position);
            index
                .writes
                .entry(action.writes.clone())
                .or_default()
                .push(position);
        }
        for (position, (line, _, _)) in build.mappings.iter().enumerate() {
            index.mappings.insert(*line, position);
        }
        for (position, (_, generated, _)) in build.declarations.iter().enumerate() {
            index
                .declarations
                .entry(generated.clone())
                .or_insert(position);
        }
        index
    }
    pub(super) fn mapping<'a>(
        &self,
        line: usize,
        build: &'a Build,
    ) -> Option<&'a (usize, String, Span)> {
        self.mappings
            .range(..=line)
            .next_back()
            .map(|(_, index)| &build.mappings[*index])
    }
    pub(super) fn source_name(&self, generated: &str, build: &Build) -> String {
        self.declarations
            .get(generated)
            .map(|index| build.declarations[*index].0.clone())
            .unwrap_or_else(|| {
                generated
                    .trim_start_matches("action_")
                    .trim_start_matches("branch_")
                    .into()
            })
    }
}
