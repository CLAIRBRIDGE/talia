use super::super::Place;
use super::graph::{Cls, Graph, React, Step};
use super::ty::Head;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

impl Graph {
    fn open(&self, c: Cls) -> bool {
        self.kinds(c).is_empty() && self.frozen[self.find(c)].is_none()
    }

    pub(super) fn defaults(&mut self) -> bool {
        let mut decided: Vec<(Cls, Vec<Cls>, Place, bool)> = Vec::new();
        for (class, items, at) in &self.tuples {
            if !self.open(*class) {
                continue;
            }
            decided.push((
                *class,
                items.clone(),
                at.clone(),
                self.tuple_wanted(*class, items.len()),
            ));
        }
        let mut fields: BTreeMap<Cls, (BTreeSet<String>, Place)> = BTreeMap::new();
        let mut maps: Vec<(Cls, Vec<(Cls, usize)>, Place)> = Vec::new();
        for react in &self.reacts {
            match react {
                React::Apply { f, args, at, .. } if self.open(*f) => {
                    maps.push((self.find(*f), args.clone(), at.clone()))
                }
                React::Sub {
                    parent,
                    step: Step::Index(args),
                    at,
                    ..
                } if self.open(*parent) => {
                    maps.push((self.find(*parent), args.clone(), at.clone()))
                }
                React::Field { rec, field, at, .. } if self.open(*rec) => {
                    let entry = fields
                        .entry(self.find(*rec))
                        .or_insert_with(|| (BTreeSet::new(), at.clone()));
                    entry.0.insert(field.clone());
                }
                React::Sub {
                    parent,
                    step: Step::Field(field),
                    at,
                    ..
                } if self.open(*parent) => {
                    let entry = fields
                        .entry(self.find(*parent))
                        .or_insert_with(|| (BTreeSet::new(), at.clone()));
                    entry.0.insert(field.clone());
                }
                _ => {}
            }
        }
        let heads_before: usize = self.heads.iter().map(|kinds| kinds.len()).sum();
        let mut changed = false;
        for (class, items, at, tuple) in decided {
            if tuple {
                let comps = self.ensure(class, Head::Tuple(items.len()), &at);
                for (item, comp) in items.iter().zip(comps) {
                    changed |= self.add_flow(*item, comp, &at);
                }
            } else {
                let elem = self.ensure(class, Head::Seq, &at)[0];
                for item in &items {
                    changed |= self.add_flow(*item, elem, &at);
                }
            }
        }
        for (class, (names, at)) in fields {
            self.ensure(class, Head::Record(names), &at);
        }
        for (class, args, at) in maps {
            if !self.open(class) {
                continue;
            }
            let key = self.ensure(class, Head::Map, &at)[0];
            if args.len() == 1 {
                changed |= self.add_flow(args[0].0, key, &at);
            } else {
                let items = self.ensure(key, Head::Tuple(args.len()), &at);
                for ((arg, _), item) in args.iter().zip(items) {
                    changed |= self.add_flow(*arg, item, &at);
                }
            }
        }
        let heads_after: usize = self.heads.iter().map(|kinds| kinds.len()).sum();
        changed || heads_after != heads_before
    }

    fn tuple_wanted(&self, class: Cls, n: usize) -> bool {
        let mut seen = HashSet::new();
        let mut queue = VecDeque::from([self.find(class)]);
        let (mut tuple, mut seq) = (false, false);
        while let Some(at) = queue.pop_front() {
            if !seen.insert(at) || seen.len() > 4096 {
                continue;
            }
            let kinds = self.kinds(at);
            tuple |= kinds.contains_key(&Head::Tuple(n));
            seq |= kinds.contains_key(&Head::Seq);
            if self.frozen[at].is_some() {
                tuple |= !self.absorbers_in(at, &Head::Tuple(n), 0).is_empty();
                seq |= !self.absorbers_in(at, &Head::Seq, 0).is_empty();
            }
            for flow in &self.flows {
                if self.find(flow.from) == at {
                    queue.push_back(self.find(flow.to));
                }
            }
        }
        tuple || (!seq && n >= 2)
    }
}
