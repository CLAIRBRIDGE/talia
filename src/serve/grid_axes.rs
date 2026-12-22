use super::*;
use serde::Serialize;
use std::collections::HashSet;

pub(super) fn base(name: &str) -> &str {
    name.split('[').next().unwrap_or(name)
}

fn evenly(len: usize, most: usize) -> Vec<usize> {
    if len <= most {
        return (0..len).collect();
    }
    (0..most)
        .map(|i| ((i as u128 * len as u128) / most as u128) as usize)
        .collect()
}

pub(super) struct CellKeys<'a> {
    data: &'a GridData,
    x: Option<usize>,
    y: Option<usize>,
    by_pair: HashMap<(u32, u32), u32>,
    by_text: HashMap<String, u32>,
    pub(super) keys: Vec<String>,
}

impl<'a> CellKeys<'a> {
    pub(super) fn new(data: &'a GridData, x: Option<usize>, y: Option<usize>) -> Self {
        Self {
            data,
            x,
            y,
            by_pair: HashMap::new(),
            by_text: HashMap::new(),
            keys: Vec::new(),
        }
    }

    pub(super) fn of(&mut self, state: usize) -> u32 {
        let pair = (self.data.at(self.y, state), self.data.at(self.x, state));
        if let Some(&id) = self.by_pair.get(&pair) {
            return id;
        }
        let text = format!(
            "{}|{}",
            self.data.text(self.y, pair.0),
            self.data.text(self.x, pair.1)
        );
        let next = self.keys.len() as u32;
        let id = *self.by_text.entry(text.clone()).or_insert(next);
        if id == next {
            self.keys.push(text);
        }
        self.by_pair.insert(pair, id);
        id
    }
}

#[derive(Serialize)]
pub(crate) struct RankedAxes {
    pub x: String,
    pub y: String,
    pub hidden: usize,
}

#[derive(Serialize)]
pub(crate) struct Ranked {
    pub pairs: Vec<RankedAxes>,
    pub sampled: bool,
}

#[derive(Serialize)]
pub(crate) struct AutoAxes {
    pub x: String,
    pub y: String,
    pub cost: usize,
    pub sibling: bool,
}

impl GridData {
    fn scored_pairs(&self) -> (Vec<RankedAxes>, bool) {
        let mut paths = self.candidate_columns();
        paths.truncate(CHOICE_PATHS);
        let states = evenly(self.state_count(), CHOICE_STATES);
        let edges = evenly(self.edges.len(), CHOICE_EDGES);
        let mut pairs = Vec::new();
        for (i, &y) in paths.iter().enumerate() {
            for &x in &paths[i + 1..] {
                pairs.push(RankedAxes {
                    x: self.names[x].clone(),
                    y: self.names[y].clone(),
                    hidden: self.hidden_by(&states, &edges, x, y),
                });
            }
        }
        let sampled = states.len() < self.state_count() || edges.len() < self.edges.len();
        (pairs, sampled)
    }

    fn hidden_by(&self, states: &[usize], edges: &[usize], x: usize, y: usize) -> usize {
        let mut keys = CellKeys::new(self, Some(x), Some(y));
        let distinct: HashSet<u32> = states.iter().map(|&state| keys.of(state)).collect();
        let mut hidden = states.len() - distinct.len();
        for &edge in edges {
            let Edge { from, to, .. } = &self.edges[edge];
            let (from, to) = (*from, *to);
            if from != ABSENT
                && to != ABSENT
                && from != to
                && keys.of(from as usize) == keys.of(to as usize)
            {
                hidden += 1;
            }
        }
        hidden
    }

    pub(crate) fn rank_axes(&self) -> Ranked {
        let (mut pairs, sampled) = self.scored_pairs();
        pairs.sort_by_key(|pair| pair.hidden);
        Ranked { pairs, sampled }
    }

    pub(crate) fn auto_axes(&self) -> Option<AutoAxes> {
        let mut best: Option<AutoAxes> = None;
        for pair in self.scored_pairs().0 {
            let sibling = base(&pair.x) == base(&pair.y);
            let better = best.as_ref().is_none_or(|best| {
                pair.hidden < best.cost || (pair.hidden == best.cost && sibling && !best.sibling)
            });
            if better {
                best = Some(AutoAxes {
                    x: pair.x,
                    y: pair.y,
                    cost: pair.hidden,
                    sibling,
                });
            }
        }
        best
    }
}
