use super::super::Place;
use super::super::ast::{DefBody, Expr, Kind};
use super::graph::{CompareKind, Expect, NodeId};
use super::relgen::{Gen, id};
use super::resolve::Resolver;
use super::ty::STy;
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Mode {
    Widen,
    Narrow,
    Skip,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Conv {
    Same,
    InPlace,
    Ctor {
        sum: usize,
        ctor: usize,
        inner: Box<Conv>,
    },
    Some(Box<Conv>),
    NoneValue,
    Record(BTreeMap<String, Conv>),
    Tuple(Vec<Conv>),
    Image(Box<Conv>),
    Values(Box<Conv>),
    List(Box<Conv>),
    Copy {
        def: String,
        ty: STy,
    },
    Narrow {
        sum: usize,
        ctor: usize,
        inner: Box<Conv>,
    },
    Unwrap(Box<Conv>),
    Field {
        sum: usize,
        field: String,
        missing: bool,
    },
    Skip(Box<Conv>),
}

pub struct Pass<'p, 'a, 'm> {
    pub r: &'p mut Resolver<'a>,
    pub rel: &'p Gen<'m>,
    pub convs: BTreeMap<NodeId, Conv>,
    pub reads: BTreeMap<NodeId, Conv>,
    pub copies: BTreeMap<(String, STy), BTreeMap<NodeId, (Conv, STy)>>,
    pub refusals: Vec<(Place, String)>,
    pub expected: BTreeMap<NodeId, STy>,
}

impl<'p, 'a, 'm> Pass<'p, 'a, 'm> {
    pub fn run(&mut self) {
        let mut base: HashMap<NodeId, Vec<(STy, Mode)>> = HashMap::new();
        let put =
            |base: &mut HashMap<NodeId, Vec<(STy, Mode)>>, node: NodeId, ty: STy, mode: Mode| {
                base.entry(node).or_default().push((ty, mode));
            };
        let g = &self.rel.g;
        for (node, slot, expect) in &g.expects {
            let ty = self.r.ty(*slot);
            let ty = match expect {
                Expect::Value => ty,
                Expect::Elements => STy::Set(Box::new(ty)),
            };
            put(&mut base, *node, ty, Mode::Widen);
        }
        for compare in &g.compares {
            let a = self.r.ty(compare.a.0);
            let b_whole = self.r.ty(compare.b.0);
            let b = match (compare.kind, &b_whole) {
                (CompareKind::Eq, _) => b_whole.clone(),
                (CompareKind::In, STy::Set(element)) => (**element).clone(),
                (CompareKind::In, STy::Opt(payload, _)) => match &**payload {
                    STy::Set(element) => (**element).clone(),
                    _ => STy::Unknown,
                },
                (CompareKind::In, _) => STy::Unknown,
            };
            match self.r.join(&a, &b) {
                Ok(j) => {
                    put(&mut base, compare.a.1, j.clone(), Mode::Widen);
                    let whole = match compare.kind {
                        CompareKind::Eq => j,
                        CompareKind::In => STy::Set(Box::new(j)),
                    };
                    put(&mut base, compare.b.1, whole, Mode::Widen);
                }
                Err(text) => self.refusals.push((compare.at.clone(), text)),
            }
        }
        for key in &g.keys {
            let mode = if key.except { Mode::Skip } else { Mode::Narrow };
            let ty = self.r.ty(key.key);
            put(&mut base, key.node, ty, mode);
        }
        let base = self.one_expectation(base);
        let finals = self.overrides(base);
        let mut nodes: Vec<NodeId> = finals.keys().copied().collect();
        nodes.sort_by_key(|node| self.rel.nodes.get(node).map(|(_, e)| super::node_key(e)));
        for node in nodes {
            let (expected, mode) = finals[&node].clone();
            if let Some(conv) = self.node_conv(node, &expected, mode) {
                self.expected.insert(node, expected.clone());
                self.convs.insert(node, conv);
            }
        }
        self.read_convs();
    }

    fn one_expectation(
        &mut self,
        base: HashMap<NodeId, Vec<(STy, Mode)>>,
    ) -> HashMap<NodeId, (STy, Mode)> {
        let mut out = HashMap::new();
        for (node, mut list) in base {
            list.sort();
            list.dedup();
            let mode = list[0].1;
            let mut joined: Result<STy, String> = Ok(list[0].0.clone());
            for (ty, other) in &list[1..] {
                joined = match joined {
                    Ok(_) if *other != mode => Err(
                        "one value meets a flow and a key (two modes of the expected-type pass)"
                            .to_string(),
                    ),
                    Ok(known) => self.r.join(&known, ty),
                    Err(text) => Err(text),
                };
            }
            match joined {
                Ok(ty) => {
                    out.insert(node, (ty, mode));
                }
                Err(text) => {
                    let at = self.rel.nodes.get(&node).map(|(_, e)| e.at.clone());
                    self.refusals
                        .push((at.unwrap_or_else(|| Place::new("sumty", 1, 1)), text));
                }
            }
        }
        out
    }

    fn overrides(&mut self, base: HashMap<NodeId, (STy, Mode)>) -> HashMap<NodeId, (STy, Mode)> {
        let mut finals = base;
        for _round in 0..64 {
            let mut changed = false;
            let current: Vec<(NodeId, (STy, Mode))> =
                finals.iter().map(|(n, e)| (*n, e.clone())).collect();
            for (node, (expected, mode)) in current {
                for (child, ty) in self.in_place_parts(node, &expected) {
                    if finals.get(&child).map(|e| &e.0) != Some(&ty) {
                        finals.insert(child, (ty, mode));
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        finals
    }

    fn found(&mut self, node: NodeId) -> STy {
        match self.rel.nodes.get(&node) {
            Some((class, _)) => self.r.ty(*class),
            None => STy::Unknown,
        }
    }

    fn in_place_parts(&mut self, node: NodeId, expected: &STy) -> Vec<(NodeId, STy)> {
        let found = self.found(node);
        let Some((_, e)) = self.rel.nodes.get(&node) else {
            return Vec::new();
        };
        let e: &Expr = e;
        if found == *expected || matches!(expected, STy::Unknown) {
            return Vec::new();
        }
        in_place(e, expected, &found)
    }

    fn node_conv(&mut self, node: NodeId, expected: &STy, mode: Mode) -> Option<Conv> {
        let mut found = self.found(node);
        if let Some(part) = self.rel.read_parts.get(&node) {
            let read = self.r.ty(*part);
            if read != found && matches!(found, STy::Sum(_) | STy::Opt(..)) {
                if read != *expected && !matches!(expected, STy::Unknown) {
                    let at = self.rel.nodes.get(&node).map(|(_, e)| e.at.clone());
                    self.refusals.push((
                        at.unwrap_or_else(|| Place::new("sumty", 1, 1)),
                        "a value of a declared sum or Option read by a set operator or Append, whose read part needs a conversion (not supported yet for a model that declares a sum)".into(),
                    ));
                }
                return None;
            }
            found = read;
        }
        if found == *expected || matches!(found, STy::Unknown) || matches!(expected, STy::Unknown) {
            return None;
        }
        let (_, e) = *self.rel.nodes.get(&node)?;
        if !self.in_place_parts(node, expected).is_empty() {
            return Some(Conv::InPlace);
        }
        let model: &'m super::super::load::Model = self.rel.model;
        let used = self.rel.uses.get(&node).cloned();
        if let (Some(def), STy::Set(_), STy::Set(_)) = (used, &found, expected)
            && let Some(DefBody::Expr(body)) = model.def_named(&def).map(|d| &d.body)
            && set_constructor(body)
        {
            self.copy(def.clone(), body, expected);
            return Some(Conv::Copy {
                def,
                ty: expected.clone(),
            });
        }
        let conv = self.conv(&found, expected, mode, Some(e), 0);
        match conv {
            Ok(Conv::Image(_)) if self.rel.infinite.contains(&node) => {
                self.refusals.push((
                    e.at.clone(),
                    "an infinite set (Nat, Int, STRING) meets a set of a declared sum or Option: it is never imaged".into(),
                ));
                None
            }
            Ok(conv) => Some(conv),
            Err(text) => {
                self.refusals.push((e.at.clone(), text));
                None
            }
        }
    }

    fn copy(&mut self, def: String, body: &'m Expr, ty: &STy) {
        let key = (def, ty.clone());
        if self.copies.contains_key(&key) || self.copies.len() > 256 {
            return;
        }
        self.copies.insert(key.clone(), BTreeMap::new());
        let mut finals: HashMap<NodeId, (STy, Mode)> =
            HashMap::from([(id(body), (ty.clone(), Mode::Widen))]);
        finals = self.overrides(finals);
        let mut convs = BTreeMap::new();
        for (node, (expected, mode)) in finals {
            if let Some(conv) = self.node_conv(node, &expected, mode) {
                convs.insert(node, (conv, expected));
            }
        }
        self.copies.insert(key, convs);
    }
}

pub fn set_constructor(e: &Expr) -> bool {
    match &e.kind {
        Kind::FnSet(..) | Kind::RecordSet(_) => true,
        Kind::Binary(op, ..) => matches!(op.as_str(), "\\cup" | "\\cap" | "\\" | ".."),
        _ => false,
    }
}

fn in_place(e: &Expr, expected: &STy, found: &STy) -> Vec<(NodeId, STy)> {
    let same_head = found.head() == expected.head();
    let element = match expected {
        STy::Set(element) => Some(&**element),
        _ => None,
    };
    match (&e.kind, expected, element) {
        (Kind::If(_, a, b), _, _) => vec![(id(a), expected.clone()), (id(b), expected.clone())],
        _ if !same_head => Vec::new(),
        (Kind::SetEnum(items), _, Some(x)) => {
            items.iter().map(|item| (id(item), x.clone())).collect()
        }
        (Kind::FnCons(_, body), STy::Map(_, v), _) => vec![(id(body), (**v).clone())],
        (Kind::Tuple(items), STy::Tuple(xs), _) => items
            .iter()
            .zip(xs)
            .map(|(item, x)| (id(item), x.clone()))
            .collect(),
        (Kind::Tuple(items), STy::Seq(x), _) => {
            items.iter().map(|item| (id(item), (**x).clone())).collect()
        }
        (Kind::Record(fields), STy::Record(xs), _) => fields
            .iter()
            .filter_map(|(name, value)| xs.get(name).map(|x| (id(value), x.clone())))
            .collect(),
        (Kind::Binary(op, a, b), _, Some(_)) if matches!(op.as_str(), "\\cup" | "\\cap" | "\\") => {
            vec![(id(a), expected.clone()), (id(b), expected.clone())]
        }
        (Kind::FnSet(_, range), _, Some(STy::Map(key, value))) => match found {
            STy::Set(f) if matches!(&**f, STy::Map(k, _) if k == key) => {
                vec![(id(range), STy::Set(value.clone()))]
            }
            _ => Vec::new(),
        },
        (Kind::RecordSet(fields), _, Some(STy::Record(xs))) => fields
            .iter()
            .filter_map(|(name, value)| {
                xs.get(name)
                    .map(|x| (id(value), STy::Set(Box::new(x.clone()))))
            })
            .collect(),
        _ => Vec::new(),
    }
}
