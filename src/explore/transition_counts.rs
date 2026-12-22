use super::*;

pub(super) enum Counts {
    Edges(HashSet<(usize, usize)>),
    Safety(HashMap<usize, Vec<usize>>),
}

impl Counts {
    pub fn new(needs_edges: bool) -> Self {
        if needs_edges {
            Self::Edges(HashSet::default())
        } else {
            Self::Safety(HashMap::default())
        }
    }

    pub fn clear(&mut self) {
        match self {
            Self::Edges(edges) => edges.clear(),
            Self::Safety(sources) => sources.clear(),
        }
    }

    pub fn len(&self) -> usize {
        match self {
            Self::Edges(edges) => edges.len(),
            Self::Safety(sources) => sources.values().map(Vec::len).sum(),
        }
    }

    pub fn insert(&mut self, source: usize, destination: usize) -> bool {
        match self {
            Self::Edges(edges) => edges.insert((source, destination)),
            Self::Safety(sources) => {
                let destinations = sources.entry(source).or_default();
                if destinations.contains(&destination) {
                    false
                } else {
                    destinations.push(destination);
                    true
                }
            }
        }
    }
}
