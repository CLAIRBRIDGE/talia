use super::*;

pub(crate) const INDEXED_REACH_MARK: &str = "__talia_reach_";

#[doc(hidden)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct IndexedReaches {
    scenarios: BTreeMap<(String, String), Vec<String>>,
    parents: BTreeMap<String, (String, String)>,
    causes: BTreeMap<String, String>,
}

impl NameTable {
    pub(crate) fn is_reach_function(&self, name: &str) -> bool {
        self.reach_functions.contains(name)
    }

    pub(crate) fn indexed_reach_carriers(&self) -> Vec<(String, String, usize)> {
        self.reach_functions
            .iter()
            .filter_map(|function| {
                let carrier = self.indexed_job(function)?;
                let levels = self.indexed_job_levels(function);
                (levels > 0).then(|| (function.clone(), carrier.to_string(), levels))
            })
            .collect()
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn indexed_reach_name(function: &str, serial: usize) -> String {
        format!("{function}{INDEXED_REACH_MARK}{serial}")
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn set_indexed_reach(
        &mut self,
        function: &str,
        scenario: &str,
        properties: Vec<(String, String)>,
    ) {
        let mut names = Vec::new();
        for (property, label) in properties {
            self.insert_generated_alias(property.clone(), label.clone());
            self.indexed_reaches
                .parents
                .insert(property.clone(), (function.to_string(), label));
            names.push(property);
        }
        self.indexed_reaches
            .scenarios
            .insert((function.to_string(), scenario.to_string()), names);
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn set_indexed_reach_cause(&mut self, function: &str, cause: String) {
        self.indexed_reaches
            .causes
            .insert(function.to_string(), cause);
    }

    pub(crate) fn indexed_reach_cause(&self, function: &str) -> Option<&str> {
        self.indexed_reaches
            .causes
            .get(function)
            .map(String::as_str)
    }

    pub(crate) fn clear_indexed_reaches(&mut self) {
        if self.indexed_reaches != IndexedReaches::default() {
            self.indexed_reaches = IndexedReaches::default();
        }
    }

    pub(crate) fn indexed_reach_built(&self, function: &str) -> bool {
        self.indexed_reaches
            .scenarios
            .keys()
            .any(|(built, _)| built == function)
    }

    pub(crate) fn indexed_reach_properties(
        &self,
        function: &str,
        scenario: &str,
    ) -> Option<&[String]> {
        self.indexed_reaches
            .scenarios
            .get(&(function.to_string(), scenario.to_string()))
            .map(Vec::as_slice)
    }

    pub(crate) fn indexed_reach_parent(&self, property: &str) -> Option<&str> {
        self.indexed_reaches
            .parents
            .get(property)
            .map(|(function, _)| function.as_str())
    }

    pub(crate) fn indexed_reach_label(&self, property: &str) -> Option<&str> {
        self.indexed_reaches
            .parents
            .get(property)
            .map(|(_, label)| label.as_str())
    }

    pub(crate) fn job_owner<'a>(&'a self, property: &'a str) -> &'a str {
        self.indexed_reach_parent(property).unwrap_or(property)
    }
}
