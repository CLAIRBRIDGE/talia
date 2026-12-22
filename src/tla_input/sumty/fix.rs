use super::super::Place;
use super::decl::Tables;
use super::graph::{Cls, Entry, Graph, Need, React, Step};
use super::ty::{Head, earlier};
use std::collections::{HashMap, HashSet, VecDeque};

const DEFAULT_ROUNDS: usize = 1_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    Normal,
    Reversed,
    #[cfg_attr(not(test), allow(dead_code))]
    Shuffled(u64),
}

pub struct Rng {
    order: Order,
    state: u64,
}

impl Rng {
    pub fn new(order: Order) -> Self {
        let state = match order {
            Order::Shuffled(seed) => seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1,
            _ => 1,
        };
        Self { order, state }
    }

    fn next(&mut self) -> u64 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        self.state
    }

    pub fn order(&mut self, n: usize) -> Vec<usize> {
        let mut indices: Vec<usize> = (0..n).collect();
        match self.order {
            Order::Normal => {}
            Order::Reversed => indices.reverse(),
            Order::Shuffled(_) => {
                for i in (1..n).rev() {
                    let j = (self.next() % (i as u64 + 1)) as usize;
                    indices.swap(i, j);
                }
            }
        }
        indices
    }
}

impl Graph {
    pub fn solve(&mut self, tables: &Tables, rng: &mut Rng) {
        let order = rng.order(self.eqs.len());
        self.unions(&order);
        self.fixpoint(tables, rng);
        for _round in 0..DEFAULT_ROUNDS {
            if !self.defaults() {
                return;
            }
            self.fixpoint(tables, rng);
        }
        self.no_fixpoint();
    }

    fn no_fixpoint(&mut self) {
        self.refuse(
            "fixpoint".into(),
            &Place::new("sumty", 1, 1),
            "internal: no fixpoint (the solver did not end within its round limit)".into(),
        );
    }

    fn fixpoint(&mut self, tables: &Tables, rng: &mut Rng) {
        for _round in 0..10_000 {
            let mut changed = false;
            for index in rng.order(self.reacts.len()) {
                let react = self.reacts[index].clone();
                changed |= self.react(tables, &react);
            }
            for index in rng.order(self.flows.len()) {
                let (from, to, at) = {
                    let flow = &self.flows[index];
                    (flow.from, flow.to, flow.at.clone())
                };
                changed |= self.propagate(from, to, &at);
            }
            if !changed {
                return;
            }
        }
        self.no_fixpoint();
    }

    fn propagate(&mut self, v: Cls, s: Cls, at: &Place) -> bool {
        let (v, s) = (self.find(v), self.find(s));
        if v == s {
            return false;
        }
        let heads: Vec<(Head, Entry)> = self.heads[v]
            .iter()
            .map(|(h, e)| (h.clone(), e.clone()))
            .collect();
        let mut changed = false;
        for (head, entry) in heads {
            if self.frozen[s].is_some() {
                for target in self.absorbers(s, &head, at) {
                    let comps = self.heads[target]
                        .get(&head)
                        .map(|e| e.comps.clone())
                        .unwrap_or_default();
                    for (from, to) in entry.comps.iter().zip(comps) {
                        changed |= self.add_flow(*from, to, at);
                    }
                }
                continue;
            }
            let known = self.heads[s]
                .get(&head)
                .map(|e| (e.comps.clone(), e.place.clone()));
            match known {
                Some((comps, place)) => {
                    if earlier(at, &place) {
                        if let Some(entry) = self.heads[s].get_mut(&head) {
                            entry.place = at.clone();
                        }
                        changed = true;
                    }
                    for (from, to) in entry.comps.iter().zip(comps) {
                        changed |= self.add_flow(*from, to, at);
                    }
                }
                None => {
                    if !entry.comps.is_empty() && self.cycle_with_component(s, v) {
                        if !self.occurs.contains(&s) {
                            self.occurs.push(s);
                        }
                        continue;
                    }
                    let comps: Vec<Cls> = (0..head.arity()).map(|_| self.fresh()).collect();
                    self.heads[s].insert(
                        head,
                        Entry {
                            comps: comps.clone(),
                            place: at.clone(),
                        },
                    );
                    changed = true;
                    for (from, to) in entry.comps.iter().zip(comps) {
                        self.add_flow(*from, to, at);
                    }
                }
            }
        }
        changed
    }

    fn cycle_with_component(&self, s: Cls, v: Cls) -> bool {
        let mut parents: HashMap<Cls, Vec<Cls>> = HashMap::new();
        for (class, kinds) in self.heads.iter().enumerate() {
            if self.find(class) != class {
                continue;
            }
            for entry in kinds.values() {
                for comp in &entry.comps {
                    parents.entry(self.find(*comp)).or_default().push(class);
                }
            }
        }
        let mut targets: HashMap<Cls, Vec<Cls>> = HashMap::new();
        for flow in &self.flows {
            targets
                .entry(self.find(flow.from))
                .or_default()
                .push(self.find(flow.to));
        }
        let (start, goal) = (self.find(s), self.find(v));
        let mut seen: HashSet<(Cls, bool)> = HashSet::new();
        let mut queue = VecDeque::from([(start, false)]);
        while let Some((at, used)) = queue.pop_front() {
            if at == goal && used {
                return true;
            }
            if !seen.insert((at, used)) {
                continue;
            }
            for next in targets.get(&at).into_iter().flatten() {
                queue.push_back((*next, used));
            }
            for next in parents.get(&at).into_iter().flatten() {
                queue.push_back((*next, true));
            }
        }
        false
    }

    pub fn occurs_place(&self, slot: Cls) -> Place {
        let edges = self.edges();
        let forward = reach(&edges, self.find(slot), false);
        let backward = reach(&edges, self.find(slot), true);
        let inside = |c: Cls| forward.contains(&c) && backward.contains(&c);
        self.flows
            .iter()
            .filter(|flow| inside(self.find(flow.from)) && inside(self.find(flow.to)))
            .map(|flow| flow.at.clone())
            .reduce(|a, b| if earlier(&b, &a) { b } else { a })
            .unwrap_or_else(|| Place::new("sumty", 1, 1))
    }

    fn edges(&self) -> Vec<(Cls, Cls)> {
        let mut edges: Vec<(Cls, Cls)> = self
            .flows
            .iter()
            .map(|f| (self.find(f.from), self.find(f.to)))
            .collect();
        for (class, kinds) in self.heads.iter().enumerate() {
            if self.find(class) == class {
                for entry in kinds.values() {
                    edges.extend(entry.comps.iter().map(|comp| (self.find(*comp), class)));
                }
            }
        }
        edges
    }

    fn view(&self, c: Cls) -> Vec<(Head, Vec<Cls>)> {
        let mut out = Vec::new();
        for (head, entry) in self.kinds(c) {
            out.push((head.clone(), entry.comps.clone()));
            if let Head::Opt(_) = head {
                for (inner, e) in self.kinds(entry.comps[0]) {
                    out.push((inner.clone(), e.comps.clone()));
                }
            }
        }
        out
    }

    fn view_kinds(&self, c: Cls) -> Vec<(Head, Vec<Cls>)> {
        let mut out = self.view(c);
        let sums: Vec<usize> = out
            .iter()
            .filter_map(|(head, _)| match head {
                Head::Sum(s) => Some(*s),
                _ => None,
            })
            .collect();
        for sum in sums {
            for head in [Head::Set, Head::Map, Head::Seq] {
                if let Some(comps) = self.payload_of(sum, &head) {
                    out.push((head, comps));
                }
            }
        }
        out
    }

    fn react(&mut self, tables: &Tables, react: &React) -> bool {
        let mut changed = false;
        match react {
            React::Elements { set, into, at } => {
                for (head, comps) in self.view_kinds(*set) {
                    if head == Head::Set {
                        changed |= self.add_flow(comps[0], *into, at);
                    }
                }
            }
            React::Read {
                cls,
                head,
                comps,
                at,
            } => {
                for (known, parts) in self.view_kinds(*cls) {
                    if known == *head {
                        for (from, to) in parts.iter().zip(comps) {
                            changed |= self.add_flow(*from, *to, at);
                        }
                    }
                }
            }
            React::Apply {
                f,
                args,
                result,
                at,
            } => {
                for (head, comps) in self.view_kinds(*f) {
                    if head == Head::Map {
                        changed |= self.add_flow(comps[1], *result, at);
                        self.keys_of(comps[0], args, false);
                    }
                }
            }
            React::Field {
                rec,
                field,
                result,
                at,
                node,
            } => {
                for (head, comps) in self.view(*rec) {
                    match head {
                        Head::Record(fields) => {
                            if let Some(index) = fields.iter().position(|f| f == field) {
                                changed |= self.add_flow(comps[index], *result, at);
                            }
                        }
                        Head::Sum(sum) => {
                            for source in
                                self.sum_sources(tables, sum, &Need::Field(field.clone()), 0)
                            {
                                changed |= self.add_flow(source, *result, at);
                            }
                        }
                        _ => {}
                    }
                }
                self.add_read(*node, *rec, Need::Field(field.clone()), at, Some(*result));
            }
            React::Sub {
                parent,
                step,
                child,
                at,
            } => {
                for (head, comps) in self.view(*parent) {
                    match (&head, step) {
                        (Head::Map, Step::Index(args)) => {
                            changed |= self.add_flow(*child, comps[1], at);
                            changed |= self.add_flow(comps[1], *child, at);
                            self.keys_of(comps[0], args, true);
                        }
                        (Head::Record(fields), Step::Field(field)) => {
                            if let Some(index) = fields.iter().position(|f| f == field) {
                                changed |= self.add_flow(*child, comps[index], at);
                                changed |= self.add_flow(comps[index], *child, at);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        changed
    }

    fn keys_of(&mut self, key: Cls, args: &[(Cls, usize)], except: bool) {
        if args.len() == 1 {
            self.add_key(args[0].1, key, except);
            return;
        }
        let items = self
            .kinds(key)
            .get(&Head::Tuple(args.len()))
            .map(|e| e.comps.clone());
        if let Some(items) = items {
            for ((_, node), item) in args.iter().zip(items) {
                self.add_key(*node, item, except);
            }
        }
    }
}

fn reach(edges: &[(Cls, Cls)], start: Cls, backward: bool) -> HashSet<Cls> {
    let mut seen = HashSet::from([start]);
    let mut stack = vec![start];
    while let Some(at) = stack.pop() {
        for (from, to) in edges {
            let (here, next) = if backward { (*to, *from) } else { (*from, *to) };
            if here == at && seen.insert(next) {
                stack.push(next);
            }
        }
    }
    seen
}
