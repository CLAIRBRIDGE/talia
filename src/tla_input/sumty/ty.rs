use super::super::Place;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Nil {
    Atom(usize),
    Lone(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum STy {
    Unknown,
    Int,
    Bool,
    Str,
    Enum(usize),
    Lone(usize),
    Atom(usize),
    Set(Box<STy>),
    Seq(Box<STy>),
    Map(Box<STy>, Box<STy>),
    Tuple(Vec<STy>),
    Record(BTreeMap<String, STy>),
    Sum(usize),
    Opt(Box<STy>, Nil),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Head {
    Int,
    Bool,
    Str,
    Enum(usize),
    Lone(usize),
    Atom(usize),
    Set,
    Seq,
    Map,
    Tuple(usize),
    Record(BTreeSet<String>),
    Sum(usize),
    Opt(Nil),
}

impl Head {
    pub fn arity(&self) -> usize {
        match self {
            Head::Set | Head::Seq | Head::Opt(_) => 1,
            Head::Map => 2,
            Head::Tuple(n) => *n,
            Head::Record(fields) => fields.len(),
            _ => 0,
        }
    }

    pub fn model_value(&self) -> bool {
        matches!(self, Head::Enum(_) | Head::Lone(_))
    }
}

impl STy {
    pub fn head(&self) -> Option<Head> {
        Some(match self {
            STy::Unknown => return None,
            STy::Int => Head::Int,
            STy::Bool => Head::Bool,
            STy::Str => Head::Str,
            STy::Enum(e) => Head::Enum(*e),
            STy::Lone(l) => Head::Lone(*l),
            STy::Atom(a) => Head::Atom(*a),
            STy::Set(_) => Head::Set,
            STy::Seq(_) => Head::Seq,
            STy::Map(..) => Head::Map,
            STy::Tuple(items) => Head::Tuple(items.len()),
            STy::Record(fields) => Head::Record(fields.keys().cloned().collect()),
            STy::Sum(s) => Head::Sum(*s),
            STy::Opt(_, nil) => Head::Opt(*nil),
        })
    }

    pub fn comps(&self) -> Vec<STy> {
        match self {
            STy::Set(inner) | STy::Seq(inner) | STy::Opt(inner, _) => vec![(**inner).clone()],
            STy::Map(key, value) => vec![(**key).clone(), (**value).clone()],
            STy::Tuple(items) => items.clone(),
            STy::Record(fields) => fields.values().cloned().collect(),
            _ => Vec::new(),
        }
    }

    pub fn build(head: &Head, mut comps: Vec<STy>) -> STy {
        let mut next = || comps.remove(0);
        match head {
            Head::Int => STy::Int,
            Head::Bool => STy::Bool,
            Head::Str => STy::Str,
            Head::Enum(e) => STy::Enum(*e),
            Head::Lone(l) => STy::Lone(*l),
            Head::Atom(a) => STy::Atom(*a),
            Head::Set => STy::Set(Box::new(next())),
            Head::Seq => STy::Seq(Box::new(next())),
            Head::Map => {
                let key = next();
                STy::Map(Box::new(key), Box::new(next()))
            }
            Head::Tuple(n) => STy::Tuple((0..*n).map(|_| next()).collect()),
            Head::Record(fields) => {
                STy::Record(fields.iter().map(|f| (f.clone(), next())).collect())
            }
            Head::Sum(s) => STy::Sum(*s),
            Head::Opt(nil) => STy::Opt(Box::new(next()), *nil),
        }
    }

    pub fn depth(&self) -> usize {
        1 + self.comps().iter().map(STy::depth).max().unwrap_or(0)
    }
}

pub fn earlier(a: &Place, b: &Place) -> bool {
    (a.file.as_ref(), a.line, a.col) < (b.file.as_ref(), b.line, b.col)
}

pub fn min_place(a: &Place, b: &Place) -> Place {
    if earlier(b, a) { b.clone() } else { a.clone() }
}

pub trait Names {
    fn sum_name(&self, sum: usize) -> String;
    fn enum_name(&self, index: usize) -> String;
    fn lone_name(&self, index: usize) -> String;
    fn atom_name(&self, index: usize) -> String;
}

pub fn show(ty: &STy, names: &dyn Names) -> String {
    let list = |items: &[STy]| {
        items
            .iter()
            .map(|item| show(item, names))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match ty {
        STy::Unknown => "_".into(),
        STy::Int => "Int".into(),
        STy::Bool => "Bool".into(),
        STy::Str => "String".into(),
        STy::Enum(e) => names.enum_name(*e),
        STy::Lone(l) => names.lone_name(*l),
        STy::Atom(a) => names.atom_name(*a),
        STy::Set(inner) => format!("Set({})", show(inner, names)),
        STy::Seq(inner) => format!("List({})", show(inner, names)),
        STy::Map(key, value) => format!("Map({}, {})", show(key, names), show(value, names)),
        STy::Tuple(items) => format!("({})", list(items)),
        STy::Record(fields) => format!(
            "[{}]",
            fields
                .iter()
                .map(|(field, ty)| format!(
                    "{}: {}",
                    field.trim_start_matches('\u{1}'),
                    show(ty, names)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        STy::Sum(s) => names.sum_name(*s),
        STy::Opt(inner, nil) => format!(
            "Option({}) none {}",
            show(inner, names),
            match nil {
                Nil::Atom(a) => names.atom_name(*a),
                Nil::Lone(l) => names.lone_name(*l),
            }
        ),
    }
}

pub fn describe(head: &Head, names: &dyn Names) -> String {
    match head {
        Head::Int => "an integer".into(),
        Head::Bool => "a Boolean".into(),
        Head::Str => "a string".into(),
        Head::Enum(_) | Head::Lone(_) => "a model value".into(),
        Head::Atom(a) => format!("the none value {}", names.atom_name(*a)),
        Head::Set => "a set".into(),
        Head::Seq => "a sequence".into(),
        Head::Map => "a function".into(),
        Head::Tuple(n) => format!("a tuple of {n}"),
        Head::Record(fields) => format!(
            "a record with the fields {}",
            fields
                .iter()
                .filter(|field| !field.starts_with('\u{1}'))
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Head::Sum(s) => format!("a value of the declared type {}", names.sum_name(*s)),
        Head::Opt(_) => "a value of a declared Option type".into(),
    }
}
