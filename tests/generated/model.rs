//! The generated model, as data. Nothing here knows Talia syntax: the printer
//! (printer.rs) is the only place that turns this into source text.

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Bool,
    /// An integer; generated values stay small.
    Int,
    /// An integer guaranteed to lie in `lo..=hi` (a range type).
    Range(i64, i64),
    Enum(usize),
    Record(usize),
    Set(Box<Ty>),
    List(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    Tuple(Vec<Ty>),
    /// A type variable, only in generic fn signatures.
    Var(String),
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

    /// A value of `self` may be used where `target` is expected, keeping the
    /// target's value guarantee (ranges, full map domains, list lengths).
    pub fn fits(&self, target: &Ty) -> bool {
        match (self, target) {
            (Ty::Bool, Ty::Bool) => true,
            (Ty::Int | Ty::Range(..), Ty::Int) => true,
            (Ty::Range(a, b), Ty::Range(c, d)) => c <= a && b <= d,
            (Ty::Enum(a), Ty::Enum(b)) | (Ty::Record(a), Ty::Record(b)) => a == b,
            (Ty::Set(a), Ty::Set(b)) | (Ty::List(a), Ty::List(b)) => a.fits(b),
            (Ty::Map(k1, v1), Ty::Map(k2, v2)) => k1 == k2 && v1.fits(v2),
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.fits(b))
            }
            (Ty::Var(a), Ty::Var(b)) => a == b,
            _ => false,
        }
    }

    pub fn subst(&self, vars: &[(String, Ty)]) -> Ty {
        match self {
            Ty::Var(name) => vars
                .iter()
                .find(|(var, _)| var == name)
                .map(|(_, ty)| ty.clone())
                .unwrap_or_else(|| self.clone()),
            Ty::Set(t) => Ty::set(t.subst(vars)),
            Ty::List(t) => Ty::list(t.subst(vars)),
            Ty::Map(k, v) => Ty::map(k.subst(vars), v.subst(vars)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.subst(vars)).collect()),
            _ => self.clone(),
        }
    }

    pub fn visit(&self, f: &mut impl FnMut(&Ty)) {
        f(self);
        match self {
            Ty::Set(t) | Ty::List(t) => t.visit(f),
            Ty::Map(k, v) => {
                k.visit(f);
                v.visit(f);
            }
            Ty::Tuple(ts) => ts.iter().for_each(|t| t.visit(f)),
            _ => {}
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    And,
    Or,
    Implies,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    NotIn,
    Subseteq,
    Add,
    Sub,
    Mul,
    Mod,
    Union,
    Intersect,
}

/// Library calls; `bool` in `Expr::Lib` says whether the namespace prefix is written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lib {
    Min,
    Max,
    SetIsEmpty,
    SetInsert,
    SetRemove,
    ListContains,
    MapKeys,
    ListToSet,
    SetToList,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Int(i64),
    Bool(bool),
    Ctor(usize, usize),
    State(usize),
    Param(usize),
    Const(usize),
    Derived(usize),
    Local(String),
    Not(Box<Expr>),
    Neg(Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    Call(usize, Vec<Expr>),
    Field(Box<Expr>, usize, usize),
    Record(usize, Vec<Expr>),
    RecordWith(usize, Box<Expr>, usize, Box<Expr>),
    SetLit(Vec<Expr>),
    ListLit(Vec<Expr>),
    MapLit(Vec<(Expr, Expr)>),
    MapUpdate(Box<Expr>, Box<Expr>, Box<Expr>),
    FromKeys(String, Box<Expr>, Box<Expr>),
    Filter(String, Box<Expr>, Box<Expr>),
    Image(Box<Expr>, String, Box<Expr>),
    ListImage(Box<Expr>, String, Box<Expr>),
    ListFilter(String, Box<Expr>, Box<Expr>),
    Quant(bool, String, Box<Expr>, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, Option<i64>, Option<i64>),
    Size(Box<Expr>),
    Lib(Lib, bool, Vec<Expr>),
    TypeSet(usize),
    RangeSet(i64, i64),
    Tuple(Vec<Expr>),
    TupleGet(Box<Expr>, usize),
    /// `case scrutinee { ... }` over enum `usize`, one arm per constructor.
    Case(Box<Expr>, usize, Vec<Expr>),
}

pub fn b(e: Expr) -> Box<Expr> {
    Box::new(e)
}

impl Expr {
    pub fn bin(op: BinOp, left: Expr, right: Expr) -> Expr {
        Expr::Bin(op, b(left), b(right))
    }

    /// Children in a fixed order, with the binder each child sees (if any).
    pub fn children_mut(&mut self) -> Vec<&mut Expr> {
        match self {
            Expr::Int(_)
            | Expr::Bool(_)
            | Expr::Ctor(..)
            | Expr::State(_)
            | Expr::Param(_)
            | Expr::Const(_)
            | Expr::Derived(_)
            | Expr::Local(_)
            | Expr::TypeSet(_)
            | Expr::RangeSet(..) => vec![],
            Expr::Not(a) | Expr::Neg(a) | Expr::Size(a) | Expr::Slice(a, ..) => vec![&mut **a],
            Expr::TupleGet(a, _) | Expr::Field(a, ..) => vec![&mut **a],
            Expr::Bin(_, a, c) | Expr::Index(a, c) => vec![&mut **a, &mut **c],
            Expr::If(a, c, d) | Expr::MapUpdate(a, c, d) => vec![&mut **a, &mut **c, &mut **d],
            Expr::Call(_, args)
            | Expr::Record(_, args)
            | Expr::SetLit(args)
            | Expr::ListLit(args)
            | Expr::Lib(_, _, args)
            | Expr::Tuple(args) => args.iter_mut().collect(),
            Expr::RecordWith(_, a, _, c) => vec![&mut **a, &mut **c],
            Expr::MapLit(entries) => {
                let mut out = Vec::new();
                for (k, v) in entries.iter_mut() {
                    out.push(k);
                    out.push(v);
                }
                out
            }
            Expr::FromKeys(_, d, v)
            | Expr::Filter(_, d, v)
            | Expr::ListFilter(_, d, v)
            | Expr::Quant(_, _, d, v) => vec![&mut **d, &mut **v],
            Expr::Image(v, _, d) | Expr::ListImage(v, _, d) => vec![&mut **v, &mut **d],
            Expr::Case(s, _, arms) => {
                let mut out: Vec<&mut Expr> = vec![&mut **s];
                out.extend(arms.iter_mut());
                out
            }
        }
    }

    pub fn children(&self) -> Vec<&Expr> {
        match self {
            Expr::Int(_)
            | Expr::Bool(_)
            | Expr::Ctor(..)
            | Expr::State(_)
            | Expr::Param(_)
            | Expr::Const(_)
            | Expr::Derived(_)
            | Expr::Local(_)
            | Expr::TypeSet(_)
            | Expr::RangeSet(..) => vec![],
            Expr::Not(a) | Expr::Neg(a) | Expr::Size(a) | Expr::Slice(a, ..) => vec![&**a],
            Expr::TupleGet(a, _) | Expr::Field(a, ..) => vec![&**a],
            Expr::Bin(_, a, c) | Expr::Index(a, c) => vec![&**a, &**c],
            Expr::If(a, c, d) | Expr::MapUpdate(a, c, d) => vec![&**a, &**c, &**d],
            Expr::Call(_, args)
            | Expr::Record(_, args)
            | Expr::SetLit(args)
            | Expr::ListLit(args)
            | Expr::Lib(_, _, args)
            | Expr::Tuple(args) => args.iter().collect(),
            Expr::RecordWith(_, a, _, c) => vec![&**a, &**c],
            Expr::MapLit(entries) => {
                let mut out = Vec::new();
                for (k, v) in entries {
                    out.push(k);
                    out.push(v);
                }
                out
            }
            Expr::FromKeys(_, d, v)
            | Expr::Filter(_, d, v)
            | Expr::ListFilter(_, d, v)
            | Expr::Quant(_, _, d, v) => vec![&**d, &**v],
            Expr::Image(v, _, d) | Expr::ListImage(v, _, d) => vec![&**v, &**d],
            Expr::Case(s, _, arms) => {
                let mut out: Vec<&Expr> = vec![&**s];
                out.extend(arms.iter());
                out
            }
        }
    }

    pub fn walk(&self, f: &mut impl FnMut(&Expr)) {
        f(self);
        for child in self.children() {
            child.walk(f);
        }
    }

    pub fn walk_mut(&mut self, f: &mut impl FnMut(&mut Expr)) {
        f(self);
        for child in self.children_mut() {
            child.walk_mut(f);
        }
    }

    /// The binder this node introduces, if any.
    pub fn binder_mut(&mut self) -> Option<&mut String> {
        match self {
            Expr::FromKeys(name, ..)
            | Expr::Filter(name, ..)
            | Expr::ListFilter(name, ..)
            | Expr::Quant(_, name, ..)
            | Expr::Image(_, name, _)
            | Expr::ListImage(_, name, _) => Some(name),
            _ => None,
        }
    }

    /// Locals read by this expression and not bound inside it.
    pub fn free_locals(&self, out: &mut Vec<String>) {
        fn go(e: &Expr, bound: &mut Vec<String>, out: &mut Vec<String>) {
            match e {
                Expr::Local(name) => {
                    if !bound.contains(name) && !out.contains(name) {
                        out.push(name.clone());
                    }
                }
                Expr::FromKeys(name, d, v)
                | Expr::Filter(name, d, v)
                | Expr::ListFilter(name, d, v)
                | Expr::Quant(_, name, d, v)
                | Expr::Image(v, name, d)
                | Expr::ListImage(v, name, d) => {
                    go(d, bound, out);
                    bound.push(name.clone());
                    go(v, bound, out);
                    bound.pop();
                }
                _ => {
                    for child in e.children() {
                        go(child, bound, out);
                    }
                }
            }
        }
        go(self, &mut Vec::new(), out);
    }

    pub fn size(&self) -> usize {
        let mut n = 0;
        self.walk(&mut |_| n += 1);
        n
    }
}

#[derive(Clone, Debug)]
pub struct EnumDecl {
    pub name: String,
    pub ctors: Vec<String>,
    pub public: bool,
    pub removed: bool,
}

#[derive(Clone, Debug)]
pub struct RecordDecl {
    pub name: String,
    pub ctor: String,
    pub fields: Vec<(String, Ty)>,
    pub public: bool,
    pub removed: bool,
}

#[derive(Clone, Debug)]
pub struct ParamDecl {
    pub name: String,
    pub ty: Ty,
    pub removed: bool,
}

#[derive(Clone, Debug)]
pub struct ConstDecl {
    pub name: String,
    pub ty: Ty,
    pub value: Expr,
    pub public: bool,
    pub removed: bool,
}

#[derive(Clone, Debug)]
pub struct Poly {
    /// Concrete instantiation of each type variable.
    pub vars: Vec<(String, Ty)>,
    /// Printed with type variables (true) or with the instantiation (false).
    pub generic: bool,
}

#[derive(Clone, Debug)]
pub struct FnDecl {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub body: Expr,
    pub poly: Option<Poly>,
    pub public: bool,
    pub removed: bool,
}

impl FnDecl {
    /// Parameter types and return type at the concrete instantiation.
    pub fn concrete_signature(&self) -> (Vec<Ty>, Ty) {
        let vars: &[(String, Ty)] = self.poly.as_ref().map_or(&[], |p| &p.vars);
        (
            self.params.iter().map(|(_, t)| t.subst(vars)).collect(),
            self.ret.subst(vars),
        )
    }

    /// Reads state, derived values or model parameters, so it lives with the
    /// state rather than in the library file.
    pub fn reads_state(&self, model: &Model) -> bool {
        let mut reads = false;
        self.body.walk(&mut |e| match e {
            Expr::State(_) | Expr::Derived(_) | Expr::Param(_) => reads = true,
            Expr::Call(f, _) if model.fns[*f].name != self.name => {
                reads |= model.fns[*f].reads_state(model)
            }
            _ => {}
        });
        reads
    }
}

#[derive(Clone, Debug)]
pub struct DerivedDecl {
    pub name: String,
    pub ty: Ty,
    pub value: Expr,
    pub removed: bool,
}

#[derive(Clone, Debug)]
pub struct StateDecl {
    pub name: String,
    /// The value type; for a fixed-key map, the type of each entry.
    pub ty: Ty,
    /// Fixed-key state map over this enum.
    pub key: Option<usize>,
    pub public: bool,
    pub removed: bool,
}

impl StateDecl {
    pub fn value_ty(&self) -> Ty {
        match self.key {
            Some(key) => Ty::map(Ty::Enum(key), self.ty.clone()),
            None => self.ty.clone(),
        }
    }
}

#[derive(Clone, Debug)]
#[allow(dead_code)] // the binder's type documents the choice
pub enum InitItem {
    Assign(usize, Expr),
    Choose(String, Ty, Expr, Vec<InitItem>),
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Require(Expr),
    Let(String, Ty, Expr),
    Choose(String, Ty, Expr, Vec<Stmt>),
    When(Expr, Vec<Stmt>, Vec<Stmt>),
    Next(Vec<Write>),
}

#[derive(Clone, Debug)]
pub enum Write {
    Whole(usize, Expr),
    Indexed(usize, Expr, Expr),
    If(Expr, Vec<Write>, Vec<Write>),
}

#[derive(Clone, Debug)]
pub struct ActionDecl {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    /// The finite domain `step` chooses each parameter from.
    pub domains: Vec<Expr>,
    pub body: Vec<Stmt>,
    pub env: bool,
    pub public: bool,
    pub removed: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StepAlt {
    Call(usize),
    Stutter,
}

#[derive(Clone, Debug)]
pub enum PropKind {
    Invariant,
    Reach,
    Always,
    Eventually,
    LeadsTo(Expr),
    EventuallyAlways,
}

#[derive(Clone, Debug)]
pub struct PropDecl {
    pub name: String,
    pub kind: PropKind,
    pub body: Expr,
    pub removed: bool,
}

#[derive(Clone, Debug)]
pub struct ScenarioDecl {
    pub name: String,
    /// One literal per model parameter, in parameter order.
    pub values: Vec<Expr>,
    pub removed: bool,
}

#[derive(Clone, Debug)]
pub struct SpecDecl {
    pub name: String,
    pub runs: Vec<usize>,
    pub fair: Vec<(usize, bool)>,
    pub allow_deadlock: bool,
    pub expects: Vec<(&'static str, Vec<usize>)>,
    pub removed: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Model {
    /// Enum domains are written as constructor sets (`{A0, B0}`), never as
    /// the type name, so the native Z3 engine can check the model.
    pub explicit_sets: bool,
    pub enums: Vec<EnumDecl>,
    pub records: Vec<RecordDecl>,
    pub params: Vec<ParamDecl>,
    pub consts: Vec<ConstDecl>,
    pub fns: Vec<FnDecl>,
    pub deriveds: Vec<DerivedDecl>,
    pub states: Vec<StateDecl>,
    pub init: Vec<InitItem>,
    pub actions: Vec<ActionDecl>,
    pub step: Vec<StepAlt>,
    pub props: Vec<PropDecl>,
    pub scenarios: Vec<ScenarioDecl>,
    pub specs: Vec<SpecDecl>,
}

/// Every expression of the model, mutably, in a fixed order.
pub fn exprs_mut(model: &mut Model) -> Vec<&mut Expr> {
    fn init_exprs<'a>(items: &'a mut [InitItem], out: &mut Vec<&'a mut Expr>) {
        for item in items {
            match item {
                InitItem::Assign(_, e) => out.push(e),
                InitItem::Choose(_, _, d, inner) => {
                    out.push(d);
                    init_exprs(inner, out);
                }
            }
        }
    }
    let mut out: Vec<&mut Expr> = Vec::new();
    for c in model.consts.iter_mut().filter(|c| !c.removed) {
        out.push(&mut c.value);
    }
    for f in model.fns.iter_mut().filter(|f| !f.removed) {
        out.push(&mut f.body);
    }
    for d in model.deriveds.iter_mut().filter(|d| !d.removed) {
        out.push(&mut d.value);
    }
    init_exprs(&mut model.init, &mut out);
    for a in model.actions.iter_mut().filter(|a| !a.removed) {
        out.extend(a.domains.iter_mut());
        stmt_exprs_mut(&mut a.body, &mut out);
    }
    for p in model.props.iter_mut().filter(|p| !p.removed) {
        out.push(&mut p.body);
        if let PropKind::LeadsTo(q) = &mut p.kind {
            out.push(q);
        }
    }
    for s in model.scenarios.iter_mut().filter(|s| !s.removed) {
        out.extend(s.values.iter_mut());
    }
    out
}

pub fn stmt_exprs_mut<'a>(stmts: &'a mut [Stmt], out: &mut Vec<&'a mut Expr>) {
    for stmt in stmts {
        match stmt {
            Stmt::Require(e) | Stmt::Let(_, _, e) => out.push(e),
            Stmt::Choose(_, _, d, inner) => {
                out.push(d);
                stmt_exprs_mut(inner, out);
            }
            Stmt::When(c, a, e) => {
                out.push(c);
                stmt_exprs_mut(a, out);
                stmt_exprs_mut(e, out);
            }
            Stmt::Next(writes) => write_exprs_mut(writes, out),
        }
    }
}

pub fn write_exprs_mut<'a>(writes: &'a mut [Write], out: &mut Vec<&'a mut Expr>) {
    for w in writes {
        match w {
            Write::Whole(_, e) => out.push(e),
            Write::Indexed(_, k, v) => {
                out.push(k);
                out.push(v);
            }
            Write::If(c, a, e) => {
                out.push(c);
                write_exprs_mut(a, out);
                write_exprs_mut(e, out);
            }
        }
    }
}

/// Every expression, read-only.
pub fn exprs(model: &Model) -> Vec<Expr> {
    let mut copy = model.clone();
    exprs_mut(&mut copy)
        .into_iter()
        .map(|e| e.clone())
        .collect()
}

/// What the live parts of the model refer to.
#[derive(Default, Debug)]
pub struct Uses {
    pub states: Vec<bool>,
    pub params: Vec<bool>,
    pub consts: Vec<bool>,
    pub fns: Vec<bool>,
    pub deriveds: Vec<bool>,
    pub enums: Vec<bool>,
    pub records: Vec<bool>,
    pub actions: Vec<bool>,
}

pub fn uses(model: &Model) -> Uses {
    let mut u = Uses {
        states: vec![false; model.states.len()],
        params: vec![false; model.params.len()],
        consts: vec![false; model.consts.len()],
        fns: vec![false; model.fns.len()],
        deriveds: vec![false; model.deriveds.len()],
        enums: vec![false; model.enums.len()],
        records: vec![false; model.records.len()],
        actions: vec![false; model.actions.len()],
    };
    let mark_ty = |u: &mut Uses, ty: &Ty| {
        ty.visit(&mut |t| match t {
            Ty::Enum(e) => u.enums[*e] = true,
            Ty::Record(r) => u.records[*r] = true,
            _ => {}
        })
    };
    for e in exprs(model) {
        e.walk(&mut |e| match e {
            Expr::State(s) => u.states[*s] = true,
            Expr::Param(p) => u.params[*p] = true,
            Expr::Const(c) => u.consts[*c] = true,
            Expr::Derived(d) => u.deriveds[*d] = true,
            Expr::Call(f, _) => u.fns[*f] = true,
            Expr::Ctor(en, _) | Expr::TypeSet(en) | Expr::Case(_, en, _) => u.enums[*en] = true,
            Expr::Record(r, _) | Expr::RecordWith(r, ..) | Expr::Field(_, r, _) => {
                u.records[*r] = true
            }
            _ => {}
        });
    }
    for r in model.records.iter().filter(|r| !r.removed) {
        for (_, t) in &r.fields {
            mark_ty(&mut u, t);
        }
    }
    for p in model.params.iter().filter(|p| !p.removed) {
        mark_ty(&mut u, &p.ty);
    }
    for c in model.consts.iter().filter(|c| !c.removed) {
        mark_ty(&mut u, &c.ty);
    }
    for f in model.fns.iter().filter(|f| !f.removed) {
        let (params, ret) = f.concrete_signature();
        for t in params.iter().chain(std::iter::once(&ret)) {
            mark_ty(&mut u, t);
        }
    }
    for d in model.deriveds.iter().filter(|d| !d.removed) {
        mark_ty(&mut u, &d.ty);
    }
    for s in model.states.iter().filter(|s| !s.removed) {
        mark_ty(&mut u, &s.value_ty());
    }
    for a in model.actions.iter().filter(|a| !a.removed) {
        for (_, t) in &a.params {
            mark_ty(&mut u, t);
        }
    }
    for alt in &model.step {
        if let StepAlt::Call(a) = alt {
            u.actions[*a] = true;
        }
    }
    for spec in model.specs.iter().filter(|s| !s.removed) {
        for (a, _) in &spec.fair {
            u.actions[*a] = true;
        }
    }
    u
}

/// Applies `f` to every statement list of every live action, outermost first.
pub fn stmt_lists_mut(model: &mut Model, f: &mut impl FnMut(&mut Vec<Stmt>)) {
    fn go(stmts: &mut Vec<Stmt>, f: &mut impl FnMut(&mut Vec<Stmt>)) {
        f(stmts);
        for stmt in stmts.iter_mut() {
            match stmt {
                Stmt::Choose(_, _, _, inner) => go(inner, f),
                Stmt::When(_, a, e) => {
                    go(a, f);
                    go(e, f);
                }
                _ => {}
            }
        }
    }
    for action in model.actions.iter_mut().filter(|a| !a.removed) {
        go(&mut action.body, f);
    }
}
