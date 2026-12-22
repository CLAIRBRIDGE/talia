use super::*;
use std::path::Path;

#[derive(Deserialize)]
struct Meta {
    variables: Vec<String>,
    paths: Vec<GraphPath>,
    values: Vec<Vec<Json>>,
    initial: Vec<u64>,
    actions: Vec<GraphAction>,
}

impl GridData {
    pub(crate) fn from_folder(dir: &Path) -> Result<Self, String> {
        let file = crate::graph_file::read(dir)?;
        let meta: Meta = serde_json::from_str(&file.meta).map_err(|error| error.to_string())?;
        let graph = Graph {
            variables: meta.variables,
            paths: meta.paths,
            values: meta.values,
            states: file.states,
            initial: meta.initial,
            actions: meta.actions,
            edges: file
                .edges
                .iter()
                .flatten()
                .map(|&id| u64::from(id))
                .collect(),
        };
        Ok(Self::new(&graph))
    }
}
