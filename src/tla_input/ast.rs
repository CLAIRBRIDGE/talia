use super::Place;

#[derive(Clone)]
pub struct Expr {
    pub kind: Kind,
    pub at: Place,
    pub casts: Vec<super::annot::AType>,
    pub(super) enabled_instance: Option<super::instance_enabled::Origin>,
    pub(super) local_instance: Option<super::Refusal>,
}

impl std::fmt::Debug for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Expr")
            .field("kind", &self.kind)
            .field("at", &self.at)
            .field("casts", &self.casts)
            .finish()
    }
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Name(String),
    Tuple(Vec<String>),
}

#[derive(Clone, Debug)]
pub struct Binder {
    pub pattern: Pattern,
    pub domain: Option<Expr>,
    pub at: Place,
}

#[derive(Clone, Debug)]
pub enum PathStep {
    Index(Vec<Expr>),
    Field(String),
}

#[derive(Clone, Debug)]
pub enum Kind {
    Num(i64),
    Str(String),
    Bool(bool),
    Name(String, Vec<Expr>),
    Through(Vec<String>, Vec<Expr>),
    Unary(String, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    Junction(bool, Vec<Expr>),
    Prime(Box<Expr>),
    Apply(Box<Expr>, Vec<Expr>),
    Field(Box<Expr>, String),
    SetEnum(Vec<Expr>),
    SetFilter(Box<Binder>, Box<Expr>),
    SetMap(Box<Expr>, Vec<Binder>),
    FnCons(Vec<Binder>, Box<Expr>),
    FnSet(Box<Expr>, Box<Expr>),
    Record(Vec<(String, Expr)>),
    RecordSet(Vec<(String, Expr)>),
    Except(Box<Expr>, Vec<(Vec<PathStep>, Expr)>),
    At,
    Tuple(Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Case(Vec<(Expr, Expr)>, Option<Box<Expr>>),
    Let(Vec<Def>, Box<Expr>),
    Quant(bool, Vec<Binder>, Box<Expr>),
    Choose(Box<Binder>, Box<Expr>),
    Unchanged(Box<Expr>),
    Enabled(Box<Expr>),
    Action(bool, Box<Expr>, Box<Expr>),
    Fair(bool, Box<Expr>, Box<Expr>),
    Always(Box<Expr>),
    Eventually(Box<Expr>),
    Lambda(Vec<String>, Box<Expr>),
    Unsupported(String),
    OpArg(String),
}

pub fn op_arg_refusal(symbol: &str) -> String {
    format!("the operator {symbol} passed as an argument (census X:opname-arg)")
}

impl Expr {
    pub fn new(kind: Kind, at: Place) -> Self {
        Self {
            kind,
            at,
            casts: Vec::new(),
            enabled_instance: None,
            local_instance: None,
        }
    }

    pub(super) fn replace_value(&mut self, mut value: Expr) {
        value.casts.append(&mut self.casts);
        if value.local_instance.is_none() {
            value.local_instance = self.local_instance.take();
        }
        *self = value;
    }
}

#[derive(Clone, Debug)]
pub struct Instance {
    pub module: String,
    pub with: Vec<(String, Expr)>,
    pub at: Place,
    pub local: bool,
}

#[derive(Clone, Debug)]
pub enum DefBody {
    Expr(Expr),
    Function(Vec<Binder>, Expr),
    Instance(Instance),
}

#[derive(Clone, Debug)]
pub struct Def {
    pub name: String,
    pub params: Vec<(String, usize)>,
    pub body: DefBody,
    pub at: Place,
    pub symbol: bool,
    pub recursive: bool,
    pub local: bool,
}

#[derive(Clone, Debug)]
pub enum Unit {
    Constants(Vec<(String, usize, Place)>),
    Variables(Vec<(String, Place)>),
    Def(Def),
    Assume(Option<String>, Expr),
    Instance(Instance),
    Skipped,
    Unsupported(String, Place),
}

#[derive(Clone, Debug)]
pub struct Module {
    pub name: String,
    pub extends: Vec<(String, Place)>,
    pub units: Vec<Unit>,
    pub at: Place,
}
