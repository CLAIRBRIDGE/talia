#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Int,
    Bool,
    Str,
    Color,
    Rec,
    Shape,
    Set(Box<Ty>),
    List(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    Pair(Box<Ty>, Box<Ty>),
}

impl Ty {
    pub fn set(element: Ty) -> Ty {
        Ty::Set(Box::new(element))
    }

    pub fn list(element: Ty) -> Ty {
        Ty::List(Box::new(element))
    }

    pub fn map(key: Ty, value: Ty) -> Ty {
        Ty::Map(Box::new(key), Box::new(value))
    }

    pub fn pair(left: Ty, right: Ty) -> Ty {
        Ty::Pair(Box::new(left), Box::new(right))
    }

    pub fn syntax(&self) -> String {
        match self {
            Ty::Int => "Int".into(),
            Ty::Bool => "Bool".into(),
            Ty::Str => "String".into(),
            Ty::Color => "Color".into(),
            Ty::Rec => "Rec".into(),
            Ty::Shape => "Shape".into(),
            Ty::Set(element) => format!("Set({})", element.syntax()),
            Ty::List(element) => format!("List({})", element.syntax()),
            Ty::Map(key, value) => format!("Map({}, {})", key.syntax(), value.syntax()),
            Ty::Pair(left, right) => format!("({}, {})", left.syntax(), right.syntax()),
        }
    }

    pub fn ordered(&self) -> bool {
        match self {
            Ty::Int | Ty::Bool | Ty::Color | Ty::Rec => true,
            Ty::Pair(left, right) => left.ordered() && right.ordered(),
            _ => false,
        }
    }
}

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Self {
        Self(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn chance(&mut self, numerator: usize, denominator: usize) -> bool {
        self.below(denominator) < numerator
    }

    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

pub const PRELUDE: &str = "type Color {
  Zed
  Alpha
  Mid
}

type Rec {
  Rec(b: Int, a: Color)
}

type Shape {
  Mark
  Pin(w: Int)
}

fn add(x: Int, y: Int) -> Int { x + y }

";

pub const TAIL: &str = "
state tick: Int

init { tick = 0 }

step { next {} }

spec main { allow Deadlock }
";

pub const TLC_LIMIT: i128 = 2_147_483_647;
