use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Default)]
pub struct Features(BTreeSet<(&'static str, String)>);

impl Features {
    pub fn add(&mut self, dimension: &'static str, value: String) {
        self.0.insert((dimension, value));
    }

    pub fn extend(&mut self, other: Features) {
        self.0.extend(other.0);
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Count {
    pub generated: u64,
    pub accepted: u64,
}

#[derive(Debug, Default)]
pub struct Coverage {
    values: BTreeMap<&'static str, BTreeMap<String, Count>>,
    pub models: Count,
    pub runs: BTreeMap<String, u64>,
    pub tallies: BTreeMap<String, u64>,
}

impl Coverage {
    pub fn add_model(&mut self, features: &Features, accepted: bool) {
        self.models.generated += 1;
        self.models.accepted += accepted as u64;
        for (dimension, value) in &features.0 {
            let count = self
                .values
                .entry(dimension)
                .or_default()
                .entry(value.clone())
                .or_default();
            count.generated += 1;
            count.accepted += accepted as u64;
        }
    }

    pub fn add_tally(&mut self, name: &str) {
        *self.tallies.entry(name.to_string()).or_default() += 1;
    }

    pub fn add_run(&mut self, name: &str) {
        *self.runs.entry(name.to_string()).or_default() += 1;
    }

    pub fn table(&self) -> String {
        let mut out = String::from("| dimension | value: accepted / generated |\n|---|---|\n");
        for (dimension, values) in &self.values {
            let cells: Vec<String> = values
                .iter()
                .map(|(value, c)| format!("{value}: {}/{}", c.accepted, c.generated))
                .collect();
            out.push_str(&format!("| {dimension} | {} |\n", cells.join("; ")));
        }
        out
    }

    pub fn acceptance_percent(&self) -> f64 {
        if self.models.generated == 0 {
            return 0.0;
        }
        100.0 * self.models.accepted as f64 / self.models.generated as f64
    }
}
