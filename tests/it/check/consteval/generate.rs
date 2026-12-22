use super::types::{Rng, TLC_LIMIT, Ty};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub struct Gen {
    pub text: String,
    pub bound: i128,
    pub peak: i128,
}

impl Gen {
    pub fn new(text: impl Into<String>, bound: i128, parts: &[&Gen]) -> Self {
        let peak = parts
            .iter()
            .map(|part| part.peak)
            .fold(bound, i128::max)
            .min(LARGE);
        Self {
            text: text.into(),
            bound: bound.min(LARGE),
            peak,
        }
    }
}

pub const LARGE: i128 = 1 << 100;
pub const SIZE: i128 = 4096;

pub struct Generator {
    pub rng: Rng,
    pub tlc: bool,
    pub repeated_keys: bool,
    pub strings: bool,
    pub enum_picks: bool,
    pub counts: BTreeMap<&'static str, usize>,
    pub(super) forms: Vec<&'static str>,
    pub(super) env: Vec<(String, Ty, i128)>,
    names: usize,
}

const INTS: &[i128] = &[0, 1, -1, 2, 3, 5, 7, -7, 10, 100, -100];
const EDGES: &[i128] = &[
    2_147_483_647,
    -2_147_483_648,
    9_223_372_036_854_775_807,
    -9_223_372_036_854_775_808,
];
const TLC_EDGES: &[i128] = &[2_147_483_647, -2_147_483_647, 65_536, -65_536];
pub const STRINGS: &[&str] = &["", "a", "b", "B", "ab", "ba", "aa", "zz", "a b", "Zed"];
pub const COLORS: &[&str] = &["Zed", "Alpha", "Mid"];

impl Generator {
    pub fn new(seed: u64, tlc: bool) -> Self {
        Self {
            rng: Rng::new(seed),
            tlc,
            repeated_keys: false,
            strings: true,
            enum_picks: true,
            counts: BTreeMap::new(),
            forms: Vec::new(),
            env: Vec::new(),
            names: 0,
        }
    }

    pub fn constant(&mut self) -> (Ty, Gen, Vec<&'static str>) {
        loop {
            let ty = self.top_type();
            let depth = 1 + self.rng.below(4);
            self.forms.clear();
            self.env.clear();
            self.names = 0;
            let expression = self.expr(&ty, depth);
            if self.tlc && expression.peak > TLC_LIMIT {
                continue;
            }
            let forms = std::mem::take(&mut self.forms);
            for form in &forms {
                *self.counts.entry(form).or_default() += 1;
            }
            return (ty, expression, forms);
        }
    }

    pub(super) fn form(&mut self, name: &'static str) {
        self.forms.push(name);
    }

    pub(super) fn fresh(&mut self) -> String {
        self.names += 1;
        format!("x{}", self.names)
    }

    fn top_type(&mut self) -> Ty {
        match self.rng.below(12) {
            0..=2 => Ty::Int,
            3..=5 => Ty::Bool,
            6 => self.scalar(),
            7 | 8 => Ty::set(self.element(1)),
            9 => Ty::list(self.element(1)),
            10 => Ty::map(self.key(), self.element(1)),
            _ => self.pair(),
        }
    }

    fn no_string(&self, ty: Ty) -> Ty {
        if ty == Ty::Str && !self.strings {
            Ty::Int
        } else {
            ty
        }
    }

    pub(super) fn scalar(&mut self) -> Ty {
        let ty = self
            .rng
            .pick(&[Ty::Int, Ty::Bool, Ty::Str, Ty::Color, Ty::Rec, Ty::Shape])
            .clone();
        self.no_string(ty)
    }

    pub(super) fn key(&mut self) -> Ty {
        let ty = self
            .rng
            .pick(&[Ty::Int, Ty::Int, Ty::Str, Ty::Color, Ty::Bool])
            .clone();
        self.no_string(ty)
    }

    pub(super) fn pair(&mut self) -> Ty {
        let pair = self
            .rng
            .pick(&[
                Ty::pair(Ty::Int, Ty::Color),
                Ty::pair(Ty::Str, Ty::Int),
                Ty::pair(Ty::Color, Ty::Bool),
                Ty::pair(Ty::Int, Ty::Int),
            ])
            .clone();
        match pair {
            Ty::Pair(left, right) => Ty::pair(self.no_string(*left), *right),
            other => other,
        }
    }

    pub(super) fn element(&mut self, room: usize) -> Ty {
        if room == 0 {
            return self.scalar();
        }
        match self.rng.below(10) {
            0..=4 => self.scalar(),
            5 | 6 => self.pair(),
            7 => Ty::set(Ty::Int),
            8 => Ty::list(Ty::Color),
            _ => Ty::map(Ty::Int, Ty::Bool),
        }
    }

    fn var(&mut self, ty: &Ty) -> Option<Gen> {
        let names = self
            .env
            .iter()
            .filter(|(_, bound, _)| bound == ty)
            .map(|(name, _, bound)| (name.clone(), *bound))
            .collect::<Vec<_>>();
        if names.is_empty() || self.rng.chance(1, 2) {
            return None;
        }
        let (name, bound) = self.rng.pick(&names).clone();
        Some(Gen::new(name, bound, &[]))
    }

    pub fn expr(&mut self, ty: &Ty, depth: usize) -> Gen {
        if let Some(var) = self.var(ty) {
            self.form(var_form(ty));
            return var;
        }
        if depth == 0 || self.rng.chance(1, 6) {
            return self.literal(ty);
        }
        match ty {
            Ty::Int => self.int(depth),
            Ty::Bool => self.boolean(depth),
            Ty::Set(element) => self.set(element, depth),
            Ty::List(element) => self.list(element, depth),
            Ty::Map(key, value) => self.map(key, value, depth),
            _ => self.other(ty, depth),
        }
    }

    pub fn literal(&mut self, ty: &Ty) -> Gen {
        self.form(literal_form(ty));
        match ty {
            Ty::Int => {
                let value = if self.rng.chance(1, 6) {
                    *self.rng.pick(if self.tlc { TLC_EDGES } else { EDGES })
                } else {
                    *self.rng.pick(INTS)
                };
                int_literal(value)
            }
            Ty::Bool => Gen::new(*self.rng.pick(&["True", "False"]), 0, &[]),
            Ty::Str => Gen::new(string_literal(self.rng.pick(STRINGS)), 0, &[]),
            Ty::Color => Gen::new(*self.rng.pick(COLORS), 0, &[]),
            Ty::Rec => {
                let b = self.literal(&Ty::Int);
                let a = self.literal(&Ty::Color);
                record(&b, &a, self.rng.chance(1, 2))
            }
            Ty::Shape => {
                if self.rng.chance(1, 3) {
                    Gen::new("Mark", 0, &[])
                } else {
                    let w = self.literal(&Ty::Int);
                    Gen::new(format!("Pin(w: {})", w.text), w.bound, &[&w])
                }
            }
            Ty::Pair(left, right) => {
                let left = self.literal(left);
                let right = self.literal(right);
                tuple(&left, &right)
            }
            Ty::Set(element) => {
                let items = self.items(element, 0, 4);
                let bound = max_bound(&items);
                let refs = items.iter().collect::<Vec<_>>();
                Gen::new(format!("{{{}}}", join(&items)), bound, &refs)
            }
            Ty::List(element) => {
                let items = self.items(element, 0, 4);
                let bound = max_bound(&items);
                let refs = items.iter().collect::<Vec<_>>();
                Gen::new(format!("[{}]", join(&items)), bound, &refs)
            }
            Ty::Map(key, value) => self.map_literal(key, value, 0),
        }
    }

    pub(super) fn items(&mut self, ty: &Ty, low: usize, high: usize) -> Vec<Gen> {
        let count = low + self.rng.below(high - low + 1);
        let mut items = (0..count).map(|_| self.literal(ty)).collect::<Vec<_>>();
        if !items.is_empty() && self.rng.chance(1, 4) {
            let repeated = items[self.rng.below(items.len())].clone();
            let at = self.rng.below(items.len() + 1);
            items.insert(at, repeated);
        }
        items
    }

    pub(super) fn small_int(&mut self, depth: usize, limit: i128) -> Gen {
        for _ in 0..4 {
            let value = self.expr(&Ty::Int, depth.min(2));
            if value.peak <= limit {
                return value;
            }
        }
        self.form("int.lit");
        int_literal(self.rng.below(limit as usize + 1) as i128 - 3)
    }
}

pub fn int_literal(value: i128) -> Gen {
    let text = if value == -9_223_372_036_854_775_808 {
        "(-9223372036854775807 - 1)".to_string()
    } else if value < 0 {
        format!("({value})")
    } else {
        value.to_string()
    };
    let parts = if value == -9_223_372_036_854_775_808 {
        vec![Gen::new("", 9_223_372_036_854_775_807, &[])]
    } else {
        Vec::new()
    };
    let refs = parts.iter().collect::<Vec<_>>();
    Gen::new(text, value.abs(), &refs)
}

pub fn string_literal(value: &str) -> String {
    format!("\"{}\"", value.replace('\\', "\\\\").replace('"', "\\\""))
}

pub fn record(b: &Gen, a: &Gen, swap: bool) -> Gen {
    let text = if swap {
        format!("Rec(a: {}, b: {})", a.text, b.text)
    } else {
        format!("Rec(b: {}, a: {})", b.text, a.text)
    };
    Gen::new(text, b.bound, &[b, a])
}

pub fn tuple(left: &Gen, right: &Gen) -> Gen {
    Gen::new(
        format!("({}, {})", left.text, right.text),
        left.bound.max(right.bound),
        &[left, right],
    )
}

pub fn join(items: &[Gen]) -> String {
    items
        .iter()
        .map(|item| item.text.as_str())
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn max_bound(items: &[Gen]) -> i128 {
    items.iter().map(|item| item.bound).max().unwrap_or(0)
}

pub(super) fn var_form(ty: &Ty) -> &'static str {
    match ty {
        Ty::Int => "int.var",
        Ty::Bool => "bool.var",
        Ty::Str => "str.var",
        Ty::Color => "color.var",
        Ty::Rec => "rec.var",
        Ty::Shape => "shape.var",
        Ty::Pair(..) => "pair.var",
        Ty::Set(_) => "set.var",
        Ty::List(_) => "list.var",
        Ty::Map(..) => "map.var",
    }
}

fn literal_form(ty: &Ty) -> &'static str {
    match ty {
        Ty::Int => "int.lit",
        Ty::Bool => "bool.lit",
        Ty::Str => "str.lit",
        Ty::Color => "color.lit",
        Ty::Rec => "rec.lit",
        Ty::Shape => "shape.lit",
        Ty::Pair(..) => "pair.lit",
        Ty::Set(_) => "set.lit",
        Ty::List(_) => "list.lit",
        Ty::Map(..) => "map.lit",
    }
}
