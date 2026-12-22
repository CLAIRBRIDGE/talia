use super::super::Place;
use super::decl::Tables;
use super::graph::{Cls, CompareKind, Graph};
use super::ty::{Head, Nil, STy, describe, earlier, min_place};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Member {
    Enum(usize),
    Lone(usize),
}

pub struct Resolver<'a> {
    pub g: &'a Graph,
    pub tables: &'a Tables,
    memo: HashMap<Cls, STy>,
    busy: HashSet<Cls>,
    pub reach: HashSet<Cls>,
    pub joined: BTreeMap<Cls, Place>,
    pub idiom: HashSet<Cls>,
    pub aliases: BTreeSet<(Member, Member)>,
    pub refusals: Vec<(Place, String)>,
    pub max_depth: usize,
    level: usize,
}

impl<'a> Resolver<'a> {
    pub fn new(g: &'a Graph, tables: &'a Tables) -> Self {
        let mut resolver = Self {
            g,
            tables,
            memo: HashMap::new(),
            busy: HashSet::new(),
            reach: HashSet::new(),
            joined: BTreeMap::new(),
            idiom: HashSet::new(),
            aliases: BTreeSet::new(),
            refusals: Vec::new(),
            max_depth: usize::MAX,
            level: 0,
        };
        resolver.compute_reach();
        resolver
    }

    fn compute_reach(&mut self) {
        let g = self.g;
        let mut pairs: Vec<(Cls, Cls)> = Vec::new();
        let mut work: Vec<(Cls, Cls)> = Vec::new();
        for compare in &g.compares {
            let b = match compare.kind {
                CompareKind::Eq => Some(g.find(compare.b.0)),
                CompareKind::In => g
                    .kinds(compare.b.0)
                    .get(&Head::Set)
                    .map(|e| g.find(e.comps[0])),
            };
            if let Some(b) = b {
                work.push((g.find(compare.a.0), b));
            }
        }
        let mut seen = HashSet::new();
        while let Some((x, y)) = work.pop() {
            if !seen.insert((x, y)) {
                continue;
            }
            pairs.push((x, y));
            for (head, entry) in g.kinds(x) {
                if let Some(other) = g.kinds(y).get(head) {
                    for (cx, cy) in entry.comps.iter().zip(&other.comps) {
                        work.push((g.find(*cx), g.find(*cy)));
                    }
                }
            }
        }
        for c in 0..g.frozen.len() {
            if g.find(c) == c && g.frozen[c].is_some() {
                self.reach.insert(c);
            }
        }
        loop {
            let before = self.reach.len();
            for flow in &g.flows {
                if self.reach.contains(&g.find(flow.to)) {
                    self.reach.insert(g.find(flow.from));
                }
            }
            for (x, y) in &pairs {
                if self.reach.contains(x) || self.reach.contains(y) {
                    self.reach.insert(*x);
                    self.reach.insert(*y);
                }
            }
            if self.reach.len() == before {
                break;
            }
        }
    }

    pub fn ty(&mut self, c: Cls) -> STy {
        let root = self.g.find(c);
        if let Some(known) = self.memo.get(&root) {
            return known.clone();
        }
        if let Some(ty) = self.g.frozen_ty(root) {
            return ty;
        }
        if self.level > self.max_depth {
            let place = lowest(self.g.kinds(root).values().map(|entry| &entry.place))
                .unwrap_or_else(|| Place::new("sumty", 1, 1));
            self.refusals.push((
                place,
                "a value that contains itself (typing class T2)".into(),
            ));
            return STy::Unknown;
        }
        if !self.busy.insert(root) {
            return STy::Unknown;
        }
        let kinds: Vec<(Head, Vec<Cls>, Place)> = self
            .g
            .kinds(root)
            .iter()
            .map(|(head, entry)| (head.clone(), entry.comps.clone(), entry.place.clone()))
            .collect();
        self.level += 1;
        let items: Vec<(Head, STy, Place)> = kinds
            .into_iter()
            .map(|(head, comps, place)| {
                let comps = comps.iter().map(|comp| self.ty(*comp)).collect();
                (head.clone(), STy::build(&head, comps), place)
            })
            .collect();
        self.level -= 1;
        let ty = match self.combine(root, items) {
            Ok(ty) => ty,
            Err((place, text)) => {
                self.refusals.push((place, text));
                STy::Unknown
            }
        };
        self.busy.remove(&root);
        self.memo.insert(root, ty.clone());
        ty
    }

    fn two_kinds(&self, items: &[(Head, STy, Place)]) -> (Place, String) {
        let mut sorted: Vec<&(Head, STy, Place)> = items.iter().collect();
        sorted.sort_by(|a, b| {
            if earlier(&a.2, &b.2) {
                std::cmp::Ordering::Less
            } else if earlier(&b.2, &a.2) {
                std::cmp::Ordering::Greater
            } else {
                a.0.cmp(&b.0)
            }
        });
        let (first, second) = (sorted[0], sorted[1]);
        (
            first.2.clone(),
            format!(
                "one value has two kinds: {} and {} (typing class T2)",
                describe(&first.0, self.tables),
                describe(&second.0, self.tables)
            ),
        )
    }

    pub fn combine(
        &mut self,
        root: Cls,
        items: Vec<(Head, STy, Place)>,
    ) -> Result<STy, (Place, String)> {
        if items.is_empty() {
            return Ok(STy::Unknown);
        }
        if items.len() == 1 {
            return Ok(items[0].1.clone());
        }
        let first_place = lowest(items.iter().map(|item| &item.2)).expect("two or more heads");
        let absorbing: Vec<usize> = items
            .iter()
            .filter_map(|(head, _, _)| match head {
                Head::Sum(s)
                    if items.iter().all(|(_, ty, _)| {
                        *ty == STy::Sum(*s) || !self.ctors_for(*s, ty).is_empty()
                    }) =>
                {
                    Some(*s)
                }
                _ => None,
            })
            .collect();
        if let [sum] = absorbing.as_slice() {
            self.joined.insert(root, first_place);
            return Ok(STy::Sum(*sum));
        }
        if items.iter().all(|(head, _, _)| head.model_value()) {
            let members: Vec<Member> = items
                .iter()
                .map(|(head, _, _)| match head {
                    Head::Enum(e) => Member::Enum(*e),
                    Head::Lone(l) => Member::Lone(*l),
                    _ => unreachable!("a model value"),
                })
                .collect();
            let first = *members.iter().min().expect("two or more heads");
            for other in &members {
                if *other != first {
                    self.aliases.insert((*other, first));
                }
            }
            return Ok(match first {
                Member::Enum(e) => STy::Enum(e),
                Member::Lone(l) => STy::Lone(l),
            });
        }
        let nils: BTreeSet<Nil> = items
            .iter()
            .filter_map(|(head, _, _)| match head {
                Head::Atom(a) => Some(Nil::Atom(*a)),
                Head::Opt(nil @ Nil::Atom(_)) => Some(*nil),
                _ => None,
            })
            .collect();
        if nils.len() > 1 {
            let place = lowest(
                items
                    .iter()
                    .filter(|(head, _, _)| matches!(head, Head::Atom(_) | Head::Opt(Nil::Atom(_))))
                    .map(|item| &item.2),
            )
            .expect("two nones");
            return Err((
                place,
                "two none values meet in one value (typing class T2, A13)".into(),
            ));
        }
        if let Some(nil) = nils.iter().next() {
            let mut rest: Vec<(Head, STy, Place)> = items
                .iter()
                .filter(|(head, _, _)| !matches!(head, Head::Atom(_)))
                .map(|(head, ty, place)| match ty {
                    STy::Opt(payload, _) => (
                        payload.head().unwrap_or(head.clone()),
                        (**payload).clone(),
                        place.clone(),
                    ),
                    _ => (head.clone(), ty.clone(), place.clone()),
                })
                .collect();
            rest.sort_by(|x, y| (&x.0, &x.1).cmp(&(&y.0, &y.1)));
            let mut merged: Vec<(Head, STy, Place)> = Vec::new();
            for (head, ty, place) in rest {
                match merged.last_mut() {
                    Some(last) if last.0 == head => {
                        let at = min_place(&last.2, &place);
                        last.1 = self.join(&last.1, &ty).map_err(|text| (at.clone(), text))?;
                        last.2 = at;
                    }
                    _ => merged.push((head, ty, place)),
                }
            }
            let payload = self.combine(root, merged)?;
            return Ok(STy::Opt(Box::new(payload), *nil));
        }
        let holding: Vec<usize> = (0..self.tables.sums.len())
            .filter(|s| {
                items
                    .iter()
                    .all(|(_, ty, _)| !self.ctors_for(*s, ty).is_empty())
            })
            .collect();
        let candidates: Vec<usize> = holding
            .iter()
            .copied()
            .filter(|outer| {
                !holding.iter().any(|inner| {
                    inner != outer && !self.ctors_for(*outer, &STy::Sum(*inner)).is_empty()
                })
            })
            .collect();
        let records = items
            .iter()
            .all(|(head, _, _)| matches!(head, Head::Record(_)));
        match (candidates.as_slice(), self.reach.contains(&root)) {
            ([sum], true) => {
                self.joined.insert(root, first_place);
                return Ok(STy::Sum(*sum));
            }
            ([_, _, ..], true) => {
                return Err((
                    first_place,
                    "two declared types can hold this value (A07)".into(),
                ));
            }
            _ => {}
        }
        let lones: Vec<usize> = items
            .iter()
            .filter_map(|(head, _, _)| match head {
                Head::Lone(l) => Some(*l),
                _ => None,
            })
            .collect();
        if let ([lone], 2) = (lones.as_slice(), items.len()) {
            let other = items
                .iter()
                .find(|(head, _, _)| !matches!(head, Head::Lone(_)))
                .expect("two heads");
            if !other.0.model_value() && !matches!(other.0, Head::Sum(_) | Head::Opt(_)) {
                self.idiom.insert(root);
                return Ok(STy::Opt(Box::new(other.1.clone()), Nil::Lone(*lone)));
            }
        }
        if records {
            return rec4(&items).ok_or_else(|| self.two_kinds(&items));
        }
        Err(self.two_kinds(&items))
    }
}

fn lowest<'p>(places: impl Iterator<Item = &'p Place>) -> Option<Place> {
    places.cloned().reduce(|a, b| min_place(&a, &b))
}

fn rec4(items: &[(Head, STy, Place)]) -> Option<STy> {
    let mut fields: BTreeMap<String, STy> = BTreeMap::new();
    for (_, ty, _) in items {
        if let STy::Record(own) = ty {
            for (name, field) in own {
                match fields.get(name) {
                    Some(known) if known != field => return None,
                    _ => {
                        fields.insert(name.clone(), field.clone());
                    }
                }
            }
        }
    }
    fields.insert(super::super::types::SHAPE.to_string(), STy::Str);
    Some(STy::Record(fields))
}
