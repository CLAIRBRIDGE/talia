use super::super::ast::{DefBody, Expr, Kind};
use super::super::scope::Global;
use super::relgen::{Gen, id};
use std::collections::HashSet;

impl<'m> Gen<'m> {
    pub fn spread_lazy(&mut self) {
        let mut work: Vec<(&'m Expr, &'static str)> = self
            .lazy_reads
            .iter()
            .filter_map(|(node, position)| self.nodes.get(node).map(|(_, e)| (*e, *position)))
            .collect();
        let mut seen: HashSet<usize> = HashSet::new();
        while let Some((e, position)) = work.pop() {
            if !seen.insert(id(e)) {
                continue;
            }
            self.lazy_reads.entry(id(e)).or_insert(position);
            let mut below: Vec<&'m Expr> = Vec::new();
            match &e.kind {
                Kind::Binary(op, left, _) if op == "\\" => below.push(left),
                Kind::If(_, then, other) => below.extend([&**then, &**other]),
                Kind::Let(_, body) | Kind::Prime(body) => below.push(body),
                Kind::Name(..) => below.extend(self.value_of_name(e)),
                _ => {}
            }
            work.extend(below.into_iter().map(|next| (next, position)));
        }
    }

    fn value_of_name(&self, e: &'m Expr) -> Vec<&'m Expr> {
        if let Some(value) = self.let_uses.get(&id(e)) {
            return vec![value];
        }
        if let Some((def, index)) = self.param_uses.get(&id(e)) {
            return self
                .call_args
                .get(def)
                .map(|calls| calls.iter().filter_map(|args| args.get(*index)).collect())
                .unwrap_or_default();
        }
        match &e.kind {
            Kind::Name(name, _) => match self.model.global(name, &e.at) {
                Ok(Global::Def(def)) => match &def.body {
                    DefBody::Expr(body) => vec![body],
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }
}
