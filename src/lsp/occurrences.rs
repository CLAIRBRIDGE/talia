#[derive(Clone, Copy)]
struct Node {
    left: usize,
    right: usize,
    first: usize,
}

pub(super) struct SpanIndex {
    starts: Vec<usize>,
    ends: Vec<usize>,
    roots: Vec<usize>,
    nodes: Vec<Node>,
    #[cfg(test)]
    visits: std::cell::Cell<usize>,
}

impl SpanIndex {
    pub(super) fn new(mut spans: Vec<(usize, usize, usize)>) -> Self {
        spans.sort_unstable();
        let mut ends: Vec<_> = spans.iter().map(|span| span.1).collect();
        ends.sort_unstable();
        ends.dedup();
        let mut result = Self {
            starts: Vec::new(),
            ends,
            roots: Vec::new(),
            nodes: vec![Node {
                left: 0,
                right: 0,
                first: usize::MAX,
            }],
            #[cfg(test)]
            visits: std::cell::Cell::new(0),
        };
        for (start, end, index) in spans {
            let rank = result.ends.binary_search(&end).unwrap();
            let root = result.roots.last().copied().unwrap_or(0);
            let root = result.insert(root, rank, index);
            result.starts.push(start);
            result.roots.push(root);
        }
        result
    }

    fn insert(&mut self, mut node: usize, rank: usize, index: usize) -> usize {
        let (mut lo, mut hi) = (0, self.ends.len());
        let mut path = Vec::new();
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            let left = rank < mid;
            path.push((node, left));
            if left {
                node = self.nodes[node].left;
                hi = mid;
            } else {
                node = self.nodes[node].right;
                lo = mid;
            }
        }
        let mut child = self.nodes.len();
        self.nodes.push(Node {
            left: 0,
            right: 0,
            first: index.min(self.nodes[node].first),
        });
        for (node, left) in path.into_iter().rev() {
            let mut parent = self.nodes[node];
            if left {
                parent.left = child;
            } else {
                parent.right = child;
            }
            parent.first = self.nodes[parent.left]
                .first
                .min(self.nodes[parent.right].first);
            child = self.nodes.len();
            self.nodes.push(parent);
        }
        child
    }

    pub(super) fn first_containing(&self, start: usize, end: usize) -> Option<usize> {
        let prefix = self.starts.partition_point(|value| *value <= start);
        if prefix == 0 {
            return None;
        }
        let rank = self.ends.partition_point(|value| *value < end);
        if rank == self.ends.len() {
            return None;
        }
        let mut node = self.roots[prefix - 1];
        let (mut lo, mut hi) = (0, self.ends.len());
        let mut first = usize::MAX;
        while hi - lo > 1 {
            #[cfg(test)]
            self.visits.set(self.visits.get() + 1);
            let mid = (lo + hi) / 2;
            if rank < mid {
                first = first.min(self.nodes[self.nodes[node].right].first);
                node = self.nodes[node].left;
                hi = mid;
            } else {
                node = self.nodes[node].right;
                lo = mid;
            }
        }
        #[cfg(test)]
        self.visits.set(self.visits.get() + 1);
        first = first.min(self.nodes[node].first);
        (first != usize::MAX).then_some(first)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn audit29_same_name_occurrences_use_logarithmic_lookup() {
        let index = SpanIndex::new((0..1024).map(|i| (i * 4, i * 4 + 3, i)).collect());
        for i in 0..1024 {
            assert_eq!(index.first_containing(i * 4, i * 4 + 2), Some(i));
        }
        assert!(index.visits.get() <= 1024 * 21, "{}", index.visits.get());
        let overlapping = SpanIndex::new(
            (0..1024)
                .flat_map(|i| [(i * 4, i * 4 + 1, i), (0, 10_000, 2048 + i)])
                .collect(),
        );
        for start in 5000..6024 {
            assert_eq!(overlapping.first_containing(start, start + 1), Some(2048));
        }
        assert!(overlapping.visits.get() <= 1024 * 12);
        let spans = vec![(4, 20, 0), (0, 30, 1), (4, 8, 2), (8, 10, 3)];
        let index = SpanIndex::new(spans.clone());
        for start in 0..32 {
            for end in start + 1..33 {
                assert_eq!(
                    index.first_containing(start, end),
                    spans
                        .iter()
                        .filter(|(a, b, _)| *a <= start && end <= *b)
                        .map(|(_, _, i)| *i)
                        .min()
                );
            }
        }
    }
}
