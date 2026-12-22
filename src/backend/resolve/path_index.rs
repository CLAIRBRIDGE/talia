use super::*;

#[derive(Default)]
struct Trie {
    children: BTreeMap<usize, usize>,
    terminal: Option<usize>,
    first: Option<usize>,
}
pub(super) struct PathIndex<'a> {
    model: &'a Model,
    nodes: Vec<Trie>,
    expressions: BTreeMap<ExprId, usize>,
    shapes: BTreeMap<String, usize>,
}
impl<'a> PathIndex<'a> {
    pub(super) fn new(model: &'a Model) -> Self {
        Self {
            model,
            nodes: vec![Trie::default()],
            expressions: BTreeMap::new(),
            shapes: BTreeMap::new(),
        }
    }
    fn expression(&mut self, id: ExprId) -> usize {
        if let Some(key) = self.expressions.get(&id) {
            return *key;
        }
        let shape = match self.model.expression(id).kind.clone() {
            ExprKind::Literal(value) => format!("literal:{value:?}"),
            ExprKind::Name(symbol) => format!("name:{}", symbol.0),
            ExprKind::Unary(operator, value) => {
                format!("unary:{operator:?}:{}", self.expression(value))
            }
            ExprKind::Binary(operator, left, right) => format!(
                "binary:{operator:?}:{}:{}",
                self.expression(left),
                self.expression(right)
            ),
            ExprKind::Call(symbol, values) => {
                let keys = values
                    .into_iter()
                    .map(|value| self.expression(value))
                    .collect::<Vec<_>>();
                format!("call:{}:{keys:?}", symbol.0)
            }
            ExprKind::Builtin(builtin, values) => {
                let keys = values
                    .into_iter()
                    .map(|value| self.expression(value))
                    .collect::<Vec<_>>();
                format!("builtin:{builtin:?}:{keys:?}")
            }
            ExprKind::Index(left, right) => {
                format!("index:{}:{}", self.expression(left), self.expression(right))
            }
            _ => format!("id:{}", id.0),
        };
        let next = self.shapes.len();
        let key = *self.shapes.entry(shape).or_insert(next);
        self.expressions.insert(id, key);
        key
    }
    pub(super) fn first_overlap(&mut self, path: &[ExprId]) -> Option<usize> {
        let mut node = 0;
        let mut first = self.nodes[0].terminal;
        for expression in path {
            let key = self.expression(*expression);
            let Some(&child) = self.nodes[node].children.get(&key) else {
                return first;
            };
            node = child;
            first = first.into_iter().chain(self.nodes[node].terminal).min();
        }
        first.into_iter().chain(self.nodes[node].first).min()
    }
    pub(super) fn insert(&mut self, path: &[ExprId], index: usize) {
        let mut node = 0;
        self.nodes[node].first.get_or_insert(index);
        for expression in path {
            let key = self.expression(*expression);
            node = if let Some(child) = self.nodes[node].children.get(&key) {
                *child
            } else {
                let child = self.nodes.len();
                self.nodes.push(Trie::default());
                self.nodes[node].children.insert(key, child);
                child
            };
            self.nodes[node].first.get_or_insert(index);
        }
        self.nodes[node].terminal.get_or_insert(index);
    }
}

#[cfg(test)]
mod cost_tests {
    use super::*;
    #[test]
    fn cost_update_paths_preserve_prefixes_and_first_overlap() {
        let checked = crate::check::check(
            crate::parser::parse(
                "paths.tal",
                "state x: Int\ninit { x = 0 }\nstep { next {} }\nspec main {}\n",
            )
            .unwrap(),
        )
        .unwrap();
        let mut model = resolve(&checked).unwrap();
        let template = model
            .expressions
            .iter()
            .find(|node| matches!(node.kind, ExprKind::Literal(Literal::Int(_))))
            .unwrap()
            .clone();
        let mut keys = Vec::new();
        for i in 0..20_000 {
            keys.push(ExprId(model.expressions.len()));
            model.expressions.push(Expression {
                kind: ExprKind::Literal(Literal::Int(i.to_string())),
                ..template.clone()
            });
        }
        let mut paths = PathIndex::new(&model);
        for (index, key) in keys.iter().enumerate() {
            assert_eq!(paths.first_overlap(&[*key]), None);
            paths.insert(&[*key], index);
        }
        for (index, key) in keys.iter().enumerate() {
            assert_eq!(paths.first_overlap(&[*key, keys[0]]), Some(index));
        }
        assert_eq!(paths.first_overlap(&[]), Some(0));
        let mut paths = PathIndex::new(&model);
        paths.insert(&[keys[0], keys[1]], 0);
        paths.insert(&[keys[0]], 1);
        assert_eq!(paths.first_overlap(&[keys[0]]), Some(0));
        assert_eq!(paths.first_overlap(&[keys[0], keys[2]]), Some(1));
    }
}
