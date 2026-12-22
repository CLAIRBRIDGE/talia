use std::collections::BTreeMap;

choice! {
    KeyTy {
        Bool,
        Enum2,
        Range2,
        Enum4,
        Range5,
        Pair,
        Enum6,
        Range10,
        NestedPair,
        Range20,
        Range40,
    }
}

choice! {
    Scalar {
        Range,
        Bool,
        Record,
    }
}

choice! {
    ValTy {
        Range,
        Bool,
        Record,
        MapBoolRange,
        MapEnumBool,
        MapRangeRecord,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Bool,
    Enum(usize),
    Range(i64),
    Tuple(Vec<Ty>),
    Record,
    Map(Box<Ty>, Box<Ty>),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Val {
    Bool(bool),
    Enum(usize, usize),
    Int(i64),
    Tuple(Vec<Val>),
    Record(i64, bool),
    Map(BTreeMap<Val, Val>),
}

const ENUM_NAMES: [&str; 6] = ["A", "B", "C", "D", "E", "F"];

impl KeyTy {
    pub fn ty(self) -> Ty {
        match self {
            KeyTy::Bool => Ty::Bool,
            KeyTy::Enum2 => Ty::Enum(2),
            KeyTy::Enum4 => Ty::Enum(4),
            KeyTy::Enum6 => Ty::Enum(6),
            KeyTy::Range2 => Ty::Range(1),
            KeyTy::Range5 => Ty::Range(4),
            KeyTy::Range10 => Ty::Range(9),
            KeyTy::Range20 => Ty::Range(19),
            KeyTy::Range40 => Ty::Range(39),
            KeyTy::Pair => Ty::Tuple(vec![Ty::Bool, Ty::Enum(3)]),
            KeyTy::NestedPair => {
                Ty::Tuple(vec![Ty::Tuple(vec![Ty::Bool, Ty::Enum(2)]), Ty::Range(1)])
            }
        }
    }
}

impl ValTy {
    pub fn ty(self) -> Ty {
        let map = |k: Ty, v: Ty| Ty::Map(Box::new(k), Box::new(v));
        match self {
            ValTy::Range => Ty::Range(2),
            ValTy::Bool => Ty::Bool,
            ValTy::Record => Ty::Record,
            ValTy::MapBoolRange => map(Ty::Bool, Ty::Range(2)),
            ValTy::MapEnumBool => map(Ty::Enum(3), Ty::Bool),
            ValTy::MapRangeRecord => map(Ty::Range(1), Ty::Record),
        }
    }
    pub fn label(self) -> &'static str {
        match self {
            ValTy::Range => "range",
            ValTy::Bool => "bool",
            ValTy::Record => "record",
            _ => "map",
        }
    }
}

impl Ty {
    pub fn text(&self) -> String {
        match self {
            Ty::Bool => "Bool".into(),
            Ty::Enum(n) => format!("Mode{n}"),
            Ty::Range(hi) => format!("0..{hi}"),
            Ty::Tuple(parts) => {
                let parts: Vec<String> = parts.iter().map(Ty::text).collect();
                format!("({})", parts.join(", "))
            }
            Ty::Record => "Rec".into(),
            Ty::Map(k, v) => format!("Map({}, {})", k.text(), v.text()),
        }
    }

    pub fn count(&self) -> usize {
        match self {
            Ty::Bool => 2,
            Ty::Enum(n) => *n,
            Ty::Range(hi) => *hi as usize + 1,
            Ty::Tuple(parts) => parts.iter().map(Ty::count).product(),
            Ty::Record => 6,
            Ty::Map(..) => usize::MAX,
        }
    }

    pub fn member(&self, index: usize) -> Val {
        let index = index % self.count().max(1);
        match self {
            Ty::Bool => Val::Bool(index == 1),
            Ty::Enum(n) => Val::Enum(index, *n),
            Ty::Range(_) => Val::Int(index as i64),
            Ty::Tuple(parts) => {
                let mut rest = index;
                let mut values = Vec::new();
                for part in parts.iter().rev() {
                    values.push(part.member(rest % part.count()));
                    rest /= part.count();
                }
                values.reverse();
                Val::Tuple(values)
            }
            Ty::Record => Val::Record((index % 3) as i64, index >= 3),
            Ty::Map(..) => self.value(index),
        }
    }

    pub fn value(&self, pick: usize) -> Val {
        match self {
            Ty::Map(key, value) => {
                let entries = (pick % 3).min(key.count());
                let mut map = BTreeMap::new();
                for i in 0..entries {
                    map.insert(key.member(pick / 3 + i), value.value(pick / 7 + i));
                }
                Val::Map(map)
            }
            other => other.member(pick),
        }
    }

    pub fn enums(&self, out: &mut std::collections::BTreeSet<usize>, record: &mut bool) {
        match self {
            Ty::Enum(n) => {
                out.insert(*n);
            }
            Ty::Tuple(parts) => parts.iter().for_each(|p| p.enums(out, record)),
            Ty::Map(k, v) => {
                k.enums(out, record);
                v.enums(out, record);
            }
            Ty::Record => *record = true,
            _ => {}
        }
    }
}

impl Val {
    pub fn text(&self) -> String {
        match self {
            Val::Bool(true) => "True".into(),
            Val::Bool(false) => "False".into(),
            Val::Enum(index, n) => format!("{}{n}", ENUM_NAMES[*index]),
            Val::Int(i) => i.to_string(),
            Val::Tuple(parts) => {
                let parts: Vec<String> = parts.iter().map(Val::text).collect();
                format!("({})", parts.join(", "))
            }
            Val::Record(a, b) => format!("Rec(a: {a}, b: {})", if *b { "True" } else { "False" }),
            Val::Map(map) if map.is_empty() => "{:}".into(),
            Val::Map(map) => {
                let entries: Vec<String> = map
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k.text(), v.text()))
                    .collect();
                format!("{{{}}}", entries.join(", "))
            }
        }
    }
}

pub fn enum_declaration(n: usize) -> String {
    let members: String = ENUM_NAMES[..n]
        .iter()
        .map(|name| format!("  {name}{n}\n"))
        .collect();
    format!("type Mode{n} {{\n{members}}}\n")
}
