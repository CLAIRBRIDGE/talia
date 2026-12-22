use super::super::Place;
use super::decl::{Mapping, Payload, Tables};
use super::graph::{Cls, Graph, Need};
use super::ty::{Head, Nil, STy, earlier, min_place};
use std::collections::{HashMap, HashSet};

type Pending = (Cls, &'static str, String);

const TWO_ANNOTATIONS: &str = "two-annotations";

impl Graph {
    pub fn unions(&mut self, order: &[usize]) {
        let eqs = self.eqs.clone();
        let mut pending: Vec<Pending> = Vec::new();
        for &index in order {
            let (a, b, _) = &eqs[index];
            self.union(*a, *b, &mut pending);
        }
        let places = self.union_places(&eqs);
        let clashes: HashSet<Cls> = pending
            .iter()
            .filter(|(_, kind, _)| *kind == TWO_ANNOTATIONS)
            .map(|(class, _, _)| self.find(*class))
            .collect();
        for (class, kind, text) in pending {
            let root = self.find(class);
            if kind != TWO_ANNOTATIONS && clashes.contains(&root) {
                continue;
            }
            let at = places
                .get(&root)
                .cloned()
                .unwrap_or_else(|| Place::new("sumty", 1, 1));
            self.refuse(format!("{kind} {root} {text}"), &at, text);
        }
    }

    fn union(&mut self, a: Cls, b: Cls, pending: &mut Vec<Pending>) {
        let mut work = vec![(a, b)];
        while let Some((a, b)) = work.pop() {
            let (a, b) = (self.compress(a), self.compress(b));
            if a == b {
                continue;
            }
            let (keep, gone) = if self.frozen[b].is_some() && self.frozen[a].is_none() {
                (b, a)
            } else {
                (a, b)
            };
            let clash =
                matches!((&self.frozen[keep], &self.frozen[gone]), (Some(x), Some(y)) if x != y);
            if clash {
                pending.push((
                    keep,
                    TWO_ANNOTATIONS,
                    "two annotated types meet in one value (A01)".into(),
                ));
            }
            self.parent[gone] = keep;
            let gone_heads = std::mem::take(&mut self.heads[gone]);
            for (head, entry) in gone_heads {
                if let Some(known) = self.heads[keep].get_mut(&head) {
                    if earlier(&entry.place, &known.place) {
                        known.place = entry.place.clone();
                    }
                    work.extend(known.comps.clone().into_iter().zip(entry.comps));
                } else if clash {
                } else if self.frozen[keep].is_some() {
                    let targets = self.absorbers_in(keep, &head, 0);
                    if targets.is_empty() {
                        pending.push((keep, "absorb", self.absorb_text(keep, &head)));
                    }
                    for target in targets {
                        let comps = self.heads[target]
                            .get(&head)
                            .map(|e| e.comps.clone())
                            .unwrap_or_default();
                        work.extend(comps.into_iter().zip(entry.comps.clone()));
                    }
                } else {
                    self.heads[keep].insert(head, entry);
                }
            }
            if self.contains_itself(keep) {
                pending.push((keep, "occurs", "a value that contains itself".into()));
            }
        }
    }

    fn union_places(&self, eqs: &[(Cls, Cls, Place)]) -> HashMap<Cls, Place> {
        let mut places: HashMap<Cls, Place> = HashMap::new();
        let mut work: Vec<Cls> = Vec::new();
        let lower = |places: &mut HashMap<Cls, Place>, class: Cls, at: &Place| -> bool {
            let new = match places.get(&class) {
                Some(known) => min_place(known, at),
                None => at.clone(),
            };
            let changed = places.get(&class) != Some(&new);
            places.insert(class, new);
            changed
        };
        for (a, _, at) in eqs {
            let root = self.find(*a);
            if lower(&mut places, root, at) {
                work.push(root);
            }
        }
        while let Some(root) = work.pop() {
            let at = places[&root].clone();
            for entry in self.heads[root].values() {
                for comp in &entry.comps {
                    let comp = self.find(*comp);
                    if lower(&mut places, comp, &at) {
                        work.push(comp);
                    }
                }
            }
        }
        places
    }

    fn contains_itself(&self, c: Cls) -> bool {
        let root = self.find(c);
        let mut stack: Vec<Cls> = self.heads[root]
            .values()
            .flat_map(|e| e.comps.clone())
            .collect();
        let mut seen = HashSet::new();
        while let Some(next) = stack.pop() {
            let next = self.find(next);
            if next == root {
                return true;
            }
            if seen.insert(next) && seen.len() < 4096 {
                stack.extend(self.heads[next].values().flat_map(|e| e.comps.clone()));
            }
        }
        false
    }

    fn absorb_text(&self, c: Cls, head: &Head) -> String {
        let ty = self.frozen[self.find(c)].clone();
        format!(
            "a value of the kind {head:?} meets the annotated type {ty:?}, which does not hold it (A09)"
        )
    }

    pub fn absorbers(&mut self, c: Cls, head: &Head, at: &Place) -> Vec<Cls> {
        let found = self.absorbers_in(c, head, 0);
        if found.is_empty() {
            let key = format!("absorb {} {head:?}", self.find(c));
            let text = self.absorb_text(c, head);
            self.refuse(key, at, text);
        }
        found
    }

    pub fn absorbers_in(&self, c: Cls, head: &Head, depth: usize) -> Vec<Cls> {
        let root = self.find(c);
        if self.heads[root].contains_key(head) || depth > 16 {
            return vec![root];
        }
        match self.frozen[root].clone() {
            Some(STy::Sum(sum)) => self.ctor_targets(sum, head, depth),
            Some(STy::Opt(_, nil)) => {
                if matches!((nil, head), (Nil::Atom(a), Head::Atom(b)) if a == *b)
                    || matches!((nil, head), (Nil::Lone(a), Head::Lone(b)) if a == *b)
                {
                    return vec![root];
                }
                let payload = self.heads[root].values().next().map(|e| e.comps[0]);
                payload
                    .map(|p| self.absorbers_in(p, head, depth + 1))
                    .unwrap_or_default()
            }
            Some(STy::Enum(_)) if head.model_value() => vec![root],
            _ => Vec::new(),
        }
    }

    fn ctor_targets(&self, sum: usize, head: &Head, depth: usize) -> Vec<Cls> {
        let classes = self.payloads[sum].clone();
        let enum_payloads: Vec<Cls> = classes
            .iter()
            .copied()
            .filter(|&c| matches!(self.frozen[self.find(c)], Some(STy::Enum(_))))
            .collect();
        match head {
            Head::Enum(e) => {
                let exact: Vec<Cls> = enum_payloads
                    .iter()
                    .copied()
                    .filter(|&c| self.frozen[self.find(c)] == Some(STy::Enum(*e)))
                    .collect();
                if !exact.is_empty() {
                    return exact;
                }
                if enum_payloads.len() == 1 {
                    enum_payloads
                } else {
                    Vec::new()
                }
            }
            Head::Lone(_) => {
                if enum_payloads.len() == 1 {
                    enum_payloads
                } else {
                    Vec::new()
                }
            }
            _ => classes
                .iter()
                .flat_map(|&c| self.absorbers_in(c, head, depth + 1))
                .collect(),
        }
    }

    pub fn sum_sources(&self, tables: &Tables, sum: usize, need: &Need, depth: usize) -> Vec<Cls> {
        if depth > 16 {
            return Vec::new();
        }
        let mut found = Vec::new();
        for (ctor, decl) in tables.sums[sum].ctors.iter().enumerate() {
            let class = self.find(self.payloads[sum][ctor]);
            match (&decl.payload, need, &tables.sums[sum].mapping) {
                (Payload::One(STy::Sum(inner)), _, _) => {
                    found.extend(self.sum_sources(tables, *inner, need, depth + 1))
                }
                (Payload::Fields(_), Need::Field(field), Mapping::Tag(_)) => {
                    if let Some((head, entry)) = self.heads[class].iter().next()
                        && let Head::Record(fields) = head
                        && let Some(index) = fields.iter().position(|f| f == field)
                    {
                        found.push(entry.comps[index]);
                    }
                }
                _ => {}
            }
        }
        found
    }
}
