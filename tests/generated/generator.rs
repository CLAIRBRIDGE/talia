//! Generates small valid models from a seed. Every expression is built at a
//! target type and keeps that type's value guarantee, so a model never fails
//! at runtime by construction: integers in a range come from literals in the
//! range or from `% n`, maps always have every key of their enum, lists have at
//! most two elements, and sets are over finite domains.

use crate::generated::model::*;
use crate::generated::rng::Rng;

pub fn generate(seed: u64) -> Model {
    let mut g = Gen {
        rng: Rng::new(seed),
        m: Model::default(),
        counter: 0,
    };
    g.build();
    g.m
}

struct Gen {
    rng: Rng,
    m: Model,
    counter: usize,
}

#[derive(Clone)]
struct Scope {
    locals: Vec<(String, Ty)>,
    state: bool,
    params: bool,
    consts: usize,
    fns: usize,
    deriveds: usize,
    /// An empty literal is allowed: its type comes from the context.
    typed: bool,
}

impl Scope {
    fn untyped(&self) -> Scope {
        Scope {
            typed: false,
            ..self.clone()
        }
    }
    fn typed(&self) -> Scope {
        Scope {
            typed: true,
            ..self.clone()
        }
    }
    fn with(&self, name: &str, ty: &Ty) -> Scope {
        let mut scope = self.untyped();
        scope.locals.push((name.to_string(), ty.clone()));
        scope
    }
}

/// Upper bound of distinct values of a state type (for the state-space budget).
fn domain_size(m: &Model, ty: &Ty) -> u64 {
    match ty {
        Ty::Bool => 2,
        Ty::Range(lo, hi) => (hi - lo + 1) as u64,
        Ty::Enum(e) => m.enums[*e].ctors.len() as u64,
        Ty::Record(r) => m.records[*r]
            .fields
            .iter()
            .map(|(_, t)| domain_size(m, t))
            .product(),
        Ty::Set(t) => 1u64 << domain_size(m, t).min(10),
        Ty::List(t) => {
            let n = domain_size(m, t);
            1 + n + n * n
        }
        Ty::Tuple(ts) => ts.iter().map(|t| domain_size(m, t)).product(),
        Ty::Map(k, v) => domain_size(m, v).pow(domain_size(m, k) as u32),
        _ => 1000,
    }
}

impl Gen {
    fn fresh(&mut self, prefix: &str) -> String {
        self.counter += 1;
        format!("{prefix}{}", self.counter)
    }

    fn build(&mut self) {
        self.m.explicit_sets = self.rng.chance(0.5);
        self.enums();
        self.records();
        self.params();
        self.consts();
        self.fns();
        self.states();
        self.deriveds();
        self.init();
        self.actions();
        self.step();
        let temporal = self.rng.chance(0.25);
        self.props(temporal);
        self.scenarios();
        self.specs(temporal);
    }

    // ----- declarations -----

    fn enums(&mut self) {
        let count = 1 + self.rng.below(2);
        for i in 0..count {
            let size = 2 + self.rng.below(2);
            let ctors = (0..size)
                .map(|c| format!("{}{i}", ["A", "B", "C"][c]))
                .collect();
            self.m.enums.push(EnumDecl {
                name: format!("Kind{i}"),
                ctors,
                public: self.rng.chance(0.2),
                removed: false,
            });
        }
    }

    fn records(&mut self) {
        if !self.rng.chance(0.5) {
            return;
        }
        let count = 2 + self.rng.below(2);
        let mut fields = Vec::new();
        for _ in 0..count {
            let ty = match self.rng.below(3) {
                0 => Ty::Bool,
                1 => Ty::Range(0, 1 + self.rng.below(2) as i64),
                _ => Ty::Enum(self.rng.below(self.m.enums.len())),
            };
            fields.push((self.fresh("fld"), ty));
        }
        let ctor = if self.rng.chance(0.8) {
            "Rec0"
        } else {
            "MkRec0"
        };
        self.m.records.push(RecordDecl {
            name: "Rec0".into(),
            ctor: ctor.into(),
            fields,
            public: self.rng.chance(0.2),
            removed: false,
        });
    }

    fn params(&mut self) {
        let count = self.rng.weighted(&[5, 3, 1]);
        for _ in 0..count {
            let ty = match self.rng.below(3) {
                0 => Ty::Int,
                1 => Ty::Bool,
                _ => Ty::set(Ty::Enum(self.rng.below(self.m.enums.len()))),
            };
            let name = self.fresh("k");
            self.m.params.push(ParamDecl {
                name,
                ty,
                removed: false,
            });
        }
    }

    fn consts(&mut self) {
        let count = self.rng.weighted(&[3, 3, 1]);
        for i in 0..count {
            let ty = match self.rng.below(3) {
                0 => Ty::set(self.enum_ty()),
                1 => Ty::Range(0, 3),
                _ => Ty::Bool,
            };
            let scope = Scope {
                locals: vec![],
                state: false,
                params: false,
                consts: i,
                fns: 0,
                deriveds: 0,
                typed: false,
            };
            let value = self.expr(&ty, &scope, 2);
            let name = self.fresh("c");
            self.m.consts.push(ConstDecl {
                name,
                ty,
                value,
                public: self.rng.chance(0.2),
                removed: false,
            });
        }
    }

    fn fns(&mut self) {
        let concrete = self.rng.weighted(&[2, 3, 2]);
        let poly = self.rng.weighted(&[2, 3, 2]);
        let mut kinds: Vec<bool> = (0..concrete).map(|_| false).collect();
        kinds.extend((0..poly).map(|_| true));
        for i in (1..kinds.len()).rev() {
            let j = self.rng.below(i + 1);
            kinds.swap(i, j);
        }
        for is_poly in kinds {
            if is_poly {
                self.poly_fn();
            } else {
                self.concrete_fn();
            }
        }
    }

    fn concrete_fn(&mut self) {
        let count = 1 + self.rng.below(2);
        let mut params = Vec::new();
        for _ in 0..count {
            let ty = self.fn_param_ty();
            params.push((self.fresh("x"), ty));
        }
        let ret = match self.rng.below(6) {
            0 => Ty::Bool,
            1 => Ty::Int,
            2 => Ty::Range(0, 2),
            3 => self.enum_ty(),
            4 => Ty::set(self.enum_ty()),
            _ => self.record_or_enum(),
        };
        let scope = Scope {
            locals: params.clone(),
            state: false,
            params: false,
            consts: self.m.consts.len(),
            fns: self.m.fns.len(),
            deriveds: 0,
            typed: true,
        };
        let body = self.expr(&ret, &scope, 2);
        let name = self.fresh("f");
        self.m.fns.push(FnDecl {
            name,
            params,
            ret,
            body,
            poly: None,
            public: self.rng.chance(0.2),
            removed: false,
        });
    }

    fn poly_fn(&mut self) {
        let template = self.rng.below(16);
        let a = Ty::Var("a".into());
        let bv = Ty::Var("b".into());
        let k = Ty::Var("k".into());
        let v = Ty::Var("v".into());
        let x = self.fresh("x");
        let y = self.fresh("x");
        let z = self.fresh("x");
        let e = self.fresh("b");
        let l = |n: &str| Expr::Local(n.to_string());
        let (name, params, ret, body, vars): (&str, Vec<(String, Ty)>, Ty, Expr, Vec<&str>) =
            match template {
                0 => (
                    "pick_if",
                    vec![
                        (x.clone(), Ty::Bool),
                        (y.clone(), a.clone()),
                        (z.clone(), a.clone()),
                    ],
                    a.clone(),
                    Expr::If(b(l(&x)), b(l(&y)), b(l(&z))),
                    vec!["a"],
                ),
                1 => (
                    "same",
                    vec![(x.clone(), a.clone()), (y.clone(), a.clone())],
                    Ty::Bool,
                    Expr::bin(BinOp::Eq, l(&x), l(&y)),
                    vec!["a"],
                ),
                2 => (
                    "has",
                    vec![(x.clone(), Ty::set(a.clone())), (y.clone(), a.clone())],
                    Ty::Bool,
                    Expr::bin(BinOp::In, l(&y), l(&x)),
                    vec!["a"],
                ),
                3 => (
                    "with_one",
                    vec![(x.clone(), Ty::set(a.clone())), (y.clone(), a.clone())],
                    Ty::set(a.clone()),
                    Expr::bin(BinOp::Union, l(&x), Expr::SetLit(vec![l(&y)])),
                    vec!["a"],
                ),
                4 => (
                    "count_of",
                    vec![(x.clone(), Ty::set(a.clone()))],
                    Ty::Int,
                    Expr::Size(b(l(&x))),
                    vec!["a"],
                ),
                5 => (
                    "first_of",
                    vec![(x.clone(), Ty::Tuple(vec![a.clone(), bv.clone()]))],
                    a.clone(),
                    Expr::TupleGet(b(l(&x)), 0),
                    vec!["a", "b"],
                ),
                6 => (
                    "swap",
                    vec![(x.clone(), Ty::Tuple(vec![a.clone(), bv.clone()]))],
                    Ty::Tuple(vec![bv.clone(), a.clone()]),
                    Expr::Tuple(vec![
                        Expr::TupleGet(b(l(&x)), 1),
                        Expr::TupleGet(b(l(&x)), 0),
                    ]),
                    vec!["a", "b"],
                ),
                7 => (
                    "common",
                    vec![
                        (x.clone(), Ty::set(a.clone())),
                        (y.clone(), Ty::set(a.clone())),
                    ],
                    Ty::set(a.clone()),
                    Expr::Filter(e.clone(), b(l(&x)), b(Expr::bin(BinOp::In, l(&e), l(&y)))),
                    vec!["a"],
                ),
                8 => (
                    "within",
                    vec![
                        (x.clone(), Ty::set(a.clone())),
                        (y.clone(), Ty::set(a.clone())),
                    ],
                    Ty::Bool,
                    Expr::bin(BinOp::Subseteq, l(&x), l(&y)),
                    vec!["a"],
                ),
                9 => (
                    "len_of",
                    vec![(x.clone(), Ty::list(a.clone()))],
                    Ty::Int,
                    Expr::Size(b(l(&x))),
                    vec!["a"],
                ),
                10 => (
                    "lookup",
                    vec![
                        (x.clone(), Ty::map(k.clone(), v.clone())),
                        (y.clone(), k.clone()),
                    ],
                    v.clone(),
                    Expr::Index(b(l(&x)), b(l(&y))),
                    vec!["k", "v"],
                ),
                11 => (
                    "head_or",
                    vec![(x.clone(), Ty::list(a.clone())), (y.clone(), a.clone())],
                    a.clone(),
                    Expr::If(
                        b(Expr::bin(BinOp::Gt, Expr::Size(b(l(&x))), Expr::Int(0))),
                        b(Expr::Index(b(l(&x)), b(Expr::Int(0)))),
                        b(l(&y)),
                    ),
                    vec!["a"],
                ),
                12 => (
                    "drop_eq",
                    vec![(x.clone(), Ty::list(a.clone())), (y.clone(), a.clone())],
                    Ty::list(a.clone()),
                    Expr::ListFilter(e.clone(), b(l(&x)), b(Expr::bin(BinOp::Ne, l(&e), l(&y)))),
                    vec!["a"],
                ),
                13 => (
                    "all_eq",
                    vec![(x.clone(), Ty::set(a.clone())), (y.clone(), a.clone())],
                    Ty::Bool,
                    Expr::Quant(
                        true,
                        e.clone(),
                        b(l(&x)),
                        b(Expr::bin(BinOp::Eq, l(&e), l(&y))),
                    ),
                    vec!["a"],
                ),
                14 => (
                    "pair_with",
                    vec![(x.clone(), Ty::set(a.clone())), (y.clone(), bv.clone())],
                    Ty::set(Ty::Tuple(vec![a.clone(), bv.clone()])),
                    Expr::Image(b(Expr::Tuple(vec![l(&e), l(&y)])), e.clone(), b(l(&x))),
                    vec!["a", "b"],
                ),
                _ => (
                    "keys_where",
                    vec![
                        (x.clone(), Ty::map(k.clone(), v.clone())),
                        (y.clone(), v.clone()),
                    ],
                    Ty::set(k.clone()),
                    Expr::Filter(
                        e.clone(),
                        b(Expr::Lib(Lib::MapKeys, true, vec![l(&x)])),
                        b(Expr::bin(BinOp::Eq, Expr::Index(b(l(&x)), b(l(&e))), l(&y))),
                    ),
                    vec!["k", "v"],
                ),
            };
        let vars = vars
            .into_iter()
            .map(|var| {
                let ty = match var {
                    "k" => self.enum_ty(),
                    "v" => match self.rng.below(3) {
                        0 => Ty::Bool,
                        1 => Ty::Range(0, 2),
                        _ => self.enum_ty(),
                    },
                    _ => self.elem_ty(),
                };
                (var.to_string(), ty)
            })
            .collect();
        let fname = self.fresh(&format!("{name}_"));
        self.m.fns.push(FnDecl {
            name: fname,
            params,
            ret,
            body,
            poly: Some(Poly {
                vars,
                generic: self.rng.chance(0.5),
            }),
            public: self.rng.chance(0.2),
            removed: false,
        });
    }

    fn states(&mut self) {
        let wanted = 2 + self.rng.below(3);
        let mut budget: u64 = 3000;
        let mut tries = 0;
        while self.m.states.len() < wanted && tries < 20 {
            tries += 1;
            let (ty, key) = match self.rng.below(10) {
                0 => (Ty::Bool, None),
                1 | 2 => (Ty::Range(0, 1 + self.rng.below(3) as i64), None),
                3 => (self.enum_ty(), None),
                4 => (Ty::set(self.enum_ty()), None),
                5 => (
                    Ty::list(if self.rng.chance(0.5) {
                        Ty::Bool
                    } else {
                        self.enum_ty()
                    }),
                    None,
                ),
                6 => {
                    let key = self.rng.below(self.m.enums.len());
                    let value = match self.rng.below(3) {
                        0 => Ty::Bool,
                        1 => Ty::Range(0, 1),
                        _ => self.enum_ty(),
                    };
                    (value, Some(key))
                }
                7 => (self.record_or_enum(), None),
                8 => (Ty::Tuple(vec![self.enum_ty(), Ty::Bool]), None),
                _ => (Ty::set(Ty::Range(0, 2)), None),
            };
            let full = match key {
                Some(k) => Ty::map(Ty::Enum(k), ty.clone()),
                None => ty.clone(),
            };
            let size = domain_size(&self.m, &full);
            if size > budget {
                continue;
            }
            budget /= size.max(1);
            let name = self.fresh("v");
            self.m.states.push(StateDecl {
                name,
                ty,
                key,
                public: self.rng.chance(0.2),
                removed: false,
            });
        }
        if self.m.states.is_empty() {
            let name = self.fresh("v");
            self.m.states.push(StateDecl {
                name,
                ty: Ty::Bool,
                key: None,
                public: false,
                removed: false,
            });
        }
    }

    fn deriveds(&mut self) {
        let count = self.rng.weighted(&[3, 3, 1]);
        for i in 0..count {
            let ty = match self.rng.below(4) {
                0 => Ty::Bool,
                1 => Ty::Int,
                2 => Ty::Range(0, 2),
                _ => Ty::set(self.enum_ty()),
            };
            let scope = self.model_scope(i);
            let value = self.expr(&ty, &scope, 2);
            let name = self.fresh("d");
            self.m.deriveds.push(DerivedDecl {
                name,
                ty,
                value,
                removed: false,
            });
        }
    }

    fn model_scope(&self, deriveds: usize) -> Scope {
        Scope {
            locals: vec![],
            state: true,
            params: true,
            consts: self.m.consts.len(),
            fns: self.m.fns.len(),
            deriveds,
            typed: false,
        }
    }

    fn init(&mut self) {
        let scope = Scope {
            locals: vec![],
            state: false,
            params: true,
            consts: self.m.consts.len(),
            fns: self.m.fns.len(),
            deriveds: 0,
            typed: true,
        };
        let choosable: Vec<usize> = (0..self.m.states.len())
            .filter(|s| {
                let st = &self.m.states[*s];
                st.key.is_none() && matches!(st.ty, Ty::Bool | Ty::Range(..) | Ty::Enum(_))
            })
            .collect();
        let chosen = if !choosable.is_empty() && self.rng.chance(0.3) {
            Some(*self.rng.pick(&choosable))
        } else {
            None
        };
        let mut items = Vec::new();
        for s in 0..self.m.states.len() {
            if Some(s) == chosen {
                continue;
            }
            let ty = self.m.states[s].value_ty();
            let value = self.expr(&ty, &scope, 1);
            items.push(InitItem::Assign(s, value));
        }
        if let Some(s) = chosen {
            let ty = self.m.states[s].ty.clone();
            let domain = self.domain_of(&ty);
            let binder = self.fresh("b");
            let inner = vec![InitItem::Assign(s, Expr::Local(binder.clone()))];
            let at = self.rng.below(items.len() + 1);
            items.insert(at, InitItem::Choose(binder, ty, domain, inner));
        }
        self.m.init = items;
    }

    /// A finite, non-empty constant domain for a scalar type.
    fn domain_of(&mut self, ty: &Ty) -> Expr {
        match ty {
            Ty::Bool => Expr::SetLit(vec![Expr::Bool(true), Expr::Bool(false)]),
            Ty::Range(lo, hi) => Expr::RangeSet(*lo, *hi),
            Ty::Enum(e) => {
                if self.rng.chance(0.7) {
                    self.type_set(*e)
                } else {
                    let n = self.m.enums[*e].ctors.len();
                    Expr::SetLit((0..n).map(|c| Expr::Ctor(*e, c)).collect())
                }
            }
            _ => unreachable!("domain_of {ty:?}"),
        }
    }

    fn actions(&mut self) {
        let count = 2 + self.rng.below(3);
        for _ in 0..count {
            let nparams = self.rng.weighted(&[5, 3, 1]);
            let mut params = Vec::new();
            let mut domains = Vec::new();
            for _ in 0..nparams {
                let ty = match self.rng.below(3) {
                    0 => self.enum_ty(),
                    1 => Ty::Range(0, 1 + self.rng.below(2) as i64),
                    _ => Ty::Bool,
                };
                domains.push(self.domain_of(&ty));
                params.push((self.fresh("q"), ty));
            }
            let mut scope = self.model_scope(self.m.deriveds.len());
            scope.locals = params.clone();
            let body = self.path(&scope, 2);
            let name = self.fresh("act");
            self.m.actions.push(ActionDecl {
                name,
                params,
                domains,
                body,
                env: self.rng.chance(0.1),
                public: self.rng.chance(0.2),
                removed: false,
            });
        }
    }

    fn path(&mut self, scope: &Scope, budget: u32) -> Vec<Stmt> {
        let mut out = Vec::new();
        for _ in 0..self.rng.weighted(&[2, 3, 1]) {
            out.push(Stmt::Require(self.expr(&Ty::Bool, scope, 2)));
        }
        let mut scope = scope.clone();
        if self.rng.chance(0.2) {
            let ty = self.simple_ty();
            let value = self.expr(&ty, &scope, 2);
            let name = self.fresh("t");
            out.push(Stmt::Let(name.clone(), ty.clone(), value));
            scope.locals.push((name, ty));
        }
        let choice = if budget == 0 {
            0
        } else {
            self.rng.weighted(&[6, 2, 2])
        };
        match choice {
            0 => out.push(Stmt::Next(self.writes(&scope))),
            1 => {
                let (ty, domain) = self.choose_domain(&scope);
                let binder = self.fresh("b");
                let inner_scope = scope.with(&binder, &ty);
                let inner = self.path(&inner_scope, budget - 1);
                out.push(Stmt::Choose(binder, ty, domain, inner));
            }
            _ => {
                let condition = self.expr(&Ty::Bool, &scope, 2);
                let then = self.path(&scope, budget - 1);
                let otherwise = self.path(&scope, budget - 1);
                out.push(Stmt::When(condition, then, otherwise));
            }
        }
        out
    }

    fn choose_domain(&mut self, scope: &Scope) -> (Ty, Expr) {
        let state_sets: Vec<(usize, Ty)> = self
            .m
            .states
            .iter()
            .enumerate()
            .filter_map(|(i, s)| match (&s.ty, s.key) {
                (Ty::Set(t), None) => Some((i, (**t).clone())),
                _ => None,
            })
            .collect();
        if scope.state && !state_sets.is_empty() && self.rng.chance(0.4) {
            let (s, ty) = self.rng.pick(&state_sets).clone();
            return (ty, Expr::State(s));
        }
        let ty = match self.rng.below(3) {
            0 => self.enum_ty(),
            1 => Ty::Range(0, 2),
            _ => Ty::Bool,
        };
        let domain = self.domain_of(&ty);
        (ty, domain)
    }

    fn writes(&mut self, scope: &Scope) -> Vec<Write> {
        let mut targets: Vec<usize> = (0..self.m.states.len()).collect();
        for i in (1..targets.len()).rev() {
            let j = self.rng.below(i + 1);
            targets.swap(i, j);
        }
        let count = 1 + self.rng.below(targets.len().min(3));
        let mut writes = Vec::new();
        for &s in &targets[..count] {
            let write = self.write(s, scope, None);
            if self.rng.chance(0.15) {
                let condition = self.expr(&Ty::Bool, scope, 1);
                // Both branches write the same way: a whole write in one branch
                // and an indexed write in the other is rejected as overlapping.
                let indexed = matches!(write, Write::Indexed(..));
                let otherwise = if self.rng.chance(0.5) {
                    vec![self.write(s, scope, Some(indexed))]
                } else {
                    vec![]
                };
                writes.push(Write::If(condition, vec![write], otherwise));
            } else {
                writes.push(write);
            }
        }
        writes
    }

    fn write(&mut self, s: usize, scope: &Scope, indexed: Option<bool>) -> Write {
        let state = self.m.states[s].clone();
        let indexed = indexed.unwrap_or_else(|| self.rng.chance(0.6));
        match state.key {
            Some(key) if indexed => {
                let k = self.expr(&Ty::Enum(key), scope, 1);
                let v = self.expr(&state.ty, &scope.typed(), 2);
                Write::Indexed(s, k, v)
            }
            _ => Write::Whole(s, self.expr(&state.value_ty(), &scope.typed(), 2)),
        }
    }

    fn step(&mut self) {
        let mut alts: Vec<StepAlt> = (0..self.m.actions.len()).map(StepAlt::Call).collect();
        if self.rng.chance(0.8) {
            alts.push(StepAlt::Stutter);
        }
        for i in (1..alts.len()).rev() {
            let j = self.rng.below(i + 1);
            alts.swap(i, j);
        }
        self.m.step = alts;
    }

    fn props(&mut self, temporal: bool) {
        let fact = self.fact();
        let name = self.fresh("inv");
        self.m.props.push(PropDecl {
            name,
            kind: PropKind::Invariant,
            body: fact,
            removed: false,
        });
        let scope = self.model_scope(self.m.deriveds.len());
        let count = 1 + self.rng.below(3);
        for _ in 0..count {
            let body = self.expr(&Ty::Bool, &scope, 3);
            let (prefix, kind) = if temporal && self.rng.chance(0.4) {
                let kind = match self.rng.below(4) {
                    0 => PropKind::Always,
                    1 => PropKind::Eventually,
                    2 => PropKind::LeadsTo(self.expr(&Ty::Bool, &scope, 2)),
                    _ => PropKind::EventuallyAlways,
                };
                ("live", kind)
            } else if self.rng.chance(0.6) {
                ("inv", PropKind::Invariant)
            } else {
                ("reach", PropKind::Reach)
            };
            let name = self.fresh(prefix);
            self.m.props.push(PropDecl {
                name,
                kind,
                body,
                removed: false,
            });
        }
    }

    /// A property that holds: a fact about the declared type of some state.
    fn fact(&mut self) -> Expr {
        let s = self.rng.below(self.m.states.len());
        let state = self.m.states[s].clone();
        let read = Expr::State(s);
        match (&state.ty, state.key) {
            (Ty::Range(lo, hi), None) => Expr::bin(
                BinOp::And,
                Expr::bin(BinOp::Ge, read.clone(), Expr::Int(*lo)),
                Expr::bin(BinOp::Le, read, Expr::Int(*hi)),
            ),
            (Ty::List(_), None) => Expr::bin(BinOp::Le, Expr::Size(b(read)), Expr::Int(2)),
            (Ty::Set(t), None) => match &**t {
                Ty::Enum(e) => Expr::bin(BinOp::Subseteq, read, self.type_set(*e)),
                _ => Expr::bin(BinOp::Le, Expr::Size(b(read)), Expr::Int(3)),
            },
            (Ty::Enum(e), None) => Expr::bin(BinOp::In, read, self.type_set(*e)),
            (Ty::Record(r), None) => {
                let range = self.m.records[*r]
                    .fields
                    .iter()
                    .position(|(_, t)| matches!(t, Ty::Range(..)));
                match range {
                    Some(f) => {
                        let Ty::Range(_, hi) = self.m.records[*r].fields[f].1 else {
                            unreachable!()
                        };
                        Expr::bin(BinOp::Le, Expr::Field(b(read), *r, f), Expr::Int(hi))
                    }
                    None => Expr::bin(BinOp::Eq, read.clone(), read),
                }
            }
            (Ty::Range(lo, _), Some(key)) => {
                let binder = self.fresh("b");
                Expr::Quant(
                    true,
                    binder.clone(),
                    b(self.type_set(key)),
                    b(Expr::bin(
                        BinOp::Ge,
                        Expr::Index(b(read), b(Expr::Local(binder))),
                        Expr::Int(*lo),
                    )),
                )
            }
            _ => Expr::bin(BinOp::Eq, read.clone(), read),
        }
    }

    fn scenarios(&mut self) {
        if self.m.params.is_empty() {
            return;
        }
        let count = 1 + self.rng.below(2);
        for _ in 0..count {
            let mut values = Vec::new();
            for p in 0..self.m.params.len() {
                let value = match self.m.params[p].ty.clone() {
                    Ty::Int => Expr::Int(self.rng.range(1, 3)),
                    Ty::Bool => Expr::Bool(self.rng.chance(0.5)),
                    Ty::Set(t) => {
                        let Ty::Enum(e) = *t else { unreachable!() };
                        let n = self.m.enums[e].ctors.len();
                        let mut members: Vec<Expr> = (0..n)
                            .filter(|_| self.rng.chance(0.6))
                            .map(|c| Expr::Ctor(e, c))
                            .collect();
                        if members.is_empty() {
                            members.push(Expr::Ctor(e, 0));
                        }
                        Expr::SetLit(members)
                    }
                    ty => unreachable!("param type {ty:?}"),
                };
                values.push(value);
            }
            let name = self.fresh("sc");
            self.m.scenarios.push(ScenarioDecl {
                name,
                values,
                removed: false,
            });
        }
    }

    fn specs(&mut self, temporal: bool) {
        let stutter = self.m.step.contains(&StepAlt::Stutter);
        let count = if self.rng.chance(0.15) { 2 } else { 1 };
        for i in 0..count {
            let mut fair = Vec::new();
            if temporal || self.rng.chance(0.1) {
                for _ in 0..1 + self.rng.below(2) {
                    let a = self.rng.below(self.m.actions.len());
                    if !fair.iter().any(|(f, _)| *f == a) {
                        fair.push((a, self.rng.chance(0.3)));
                    }
                }
            }
            let runs = if self.m.scenarios.is_empty() || self.rng.chance(0.5) {
                vec![]
            } else if count == 2 || self.rng.chance(0.5) {
                vec![self.rng.below(self.m.scenarios.len())]
            } else {
                (0..self.m.scenarios.len()).collect()
            };
            let expects = if self.rng.chance(0.5) {
                vec![("Holds", vec![0])]
            } else {
                vec![]
            };
            let name = if i == 0 {
                "main".into()
            } else {
                self.fresh("alt")
            };
            let allow_deadlock = !stutter && self.rng.chance(0.5);
            self.m.specs.push(SpecDecl {
                name,
                runs,
                fair,
                allow_deadlock,
                expects,
                removed: false,
            });
        }
    }

    /// Every constructor of an enum, as the type name or as a set literal.
    fn type_set(&self, e: usize) -> Expr {
        if self.m.explicit_sets {
            Expr::SetLit(
                (0..self.m.enums[e].ctors.len())
                    .map(|c| Expr::Ctor(e, c))
                    .collect(),
            )
        } else {
            Expr::TypeSet(e)
        }
    }

    // ----- types -----

    fn enum_ty(&mut self) -> Ty {
        Ty::Enum(self.rng.below(self.m.enums.len()))
    }

    fn record_or_enum(&mut self) -> Ty {
        if !self.m.records.is_empty() && self.rng.chance(0.7) {
            Ty::Record(0)
        } else {
            self.enum_ty()
        }
    }

    /// Element types of sets and lists.
    fn elem_ty(&mut self) -> Ty {
        match self.rng.below(5) {
            0 => Ty::Bool,
            1 => Ty::Range(0, 2),
            2 | 3 => self.enum_ty(),
            _ => self.record_or_enum(),
        }
    }

    /// Types for `let`, equality and other comparisons.
    fn simple_ty(&mut self) -> Ty {
        match self.rng.below(8) {
            0 => Ty::Bool,
            1 => Ty::Int,
            2 => Ty::Range(0, 2),
            3 => self.enum_ty(),
            4 => self.record_or_enum(),
            5 => Ty::set(self.elem_ty()),
            6 => Ty::list(Ty::Bool),
            _ => Ty::map(self.enum_ty(), Ty::Bool),
        }
    }

    fn fn_param_ty(&mut self) -> Ty {
        match self.rng.below(7) {
            0 => Ty::Bool,
            1 => Ty::Int,
            2 => Ty::Range(0, 2),
            3 => self.enum_ty(),
            4 => Ty::set(self.enum_ty()),
            5 => self.record_or_enum(),
            _ => Ty::list(Ty::Bool),
        }
    }

    // ----- expressions -----

    fn expr(&mut self, ty: &Ty, scope: &Scope, depth: u32) -> Expr {
        if depth == 0 || self.rng.chance(0.25) {
            return self.leaf(ty, scope);
        }
        let d = depth - 1;
        match ty {
            Ty::Bool => self.bool_expr(scope, d),
            Ty::Int => self.int_expr(scope, d),
            Ty::Range(lo, hi) => self.range_expr(*lo, *hi, scope, d),
            Ty::Enum(_) => self
                .composite(ty, scope, d)
                .unwrap_or_else(|| self.leaf(ty, scope)),
            Ty::Record(r) => self.record_expr(*r, scope, d),
            Ty::Set(t) => self.set_expr(t, scope, d),
            Ty::List(t) => self.list_expr(t, scope, d),
            Ty::Map(k, v) => self.map_expr(k, v, scope, d),
            Ty::Tuple(ts) => Expr::Tuple(
                ts.iter()
                    .map(|t| self.expr(t, &scope.untyped(), d))
                    .collect(),
            ),
            Ty::Var(_) => unreachable!("type variable in a generated expression"),
        }
    }

    fn vars_fitting(&self, ty: &Ty, scope: &Scope) -> Vec<Expr> {
        let mut out = Vec::new();
        for (name, t) in &scope.locals {
            if t.fits(ty) {
                out.push(Expr::Local(name.clone()));
            }
        }
        if scope.state {
            for (i, s) in self.m.states.iter().enumerate() {
                if s.value_ty().fits(ty) {
                    out.push(Expr::State(i));
                }
            }
            for (i, d) in self.m.deriveds.iter().enumerate().take(scope.deriveds) {
                if d.ty.fits(ty) {
                    out.push(Expr::Derived(i));
                }
            }
        }
        if scope.params {
            for (i, p) in self.m.params.iter().enumerate() {
                if p.ty.fits(ty) {
                    out.push(Expr::Param(i));
                }
            }
        }
        for (i, c) in self.m.consts.iter().enumerate().take(scope.consts) {
            if c.ty.fits(ty) {
                out.push(Expr::Const(i));
            }
        }
        out
    }

    fn leaf(&mut self, ty: &Ty, scope: &Scope) -> Expr {
        let vars = self.vars_fitting(ty, scope);
        if !vars.is_empty() && self.rng.chance(0.65) {
            return self.rng.pick(&vars).clone();
        }
        self.literal(ty, scope)
    }

    fn literal(&mut self, ty: &Ty, scope: &Scope) -> Expr {
        match ty {
            Ty::Bool => Expr::Bool(self.rng.chance(0.5)),
            Ty::Int => Expr::Int(self.rng.range(0, 3)),
            Ty::Range(lo, hi) => Expr::Int(self.rng.range(*lo, *hi)),
            Ty::Enum(e) => {
                let n = self.m.enums[*e].ctors.len();
                Expr::Ctor(*e, self.rng.below(n))
            }
            Ty::Record(r) => {
                let fields: Vec<Ty> = self.m.records[*r]
                    .fields
                    .iter()
                    .map(|(_, t)| t.clone())
                    .collect();
                let typed = scope.typed();
                Expr::Record(*r, fields.iter().map(|t| self.literal(t, &typed)).collect())
            }
            Ty::Set(t) => {
                let n = if scope.typed {
                    self.rng.below(3)
                } else {
                    1 + self.rng.below(2)
                };
                let inner = scope.untyped();
                Expr::SetLit((0..n).map(|_| self.literal(t, &inner)).collect())
            }
            Ty::List(t) => {
                let n = if scope.typed {
                    self.rng.below(3)
                } else {
                    1 + self.rng.below(2)
                };
                let inner = scope.untyped();
                Expr::ListLit((0..n).map(|_| self.literal(t, &inner)).collect())
            }
            Ty::Map(k, v) => {
                let Ty::Enum(e) = **k else {
                    unreachable!("map key {k:?}")
                };
                let inner = scope.untyped();
                if self.rng.chance(0.5) {
                    let binder = self.fresh("b");
                    let value = self.literal(v, &inner);
                    let domain = self.type_set(e);
                    Expr::FromKeys(binder, b(domain), b(value))
                } else {
                    let n = self.m.enums[e].ctors.len();
                    Expr::MapLit(
                        (0..n)
                            .map(|c| (Expr::Ctor(e, c), self.literal(v, &inner)))
                            .collect(),
                    )
                }
            }
            Ty::Tuple(ts) => {
                let inner = scope.untyped();
                Expr::Tuple(ts.iter().map(|t| self.literal(t, &inner)).collect())
            }
            Ty::Var(_) => unreachable!(),
        }
    }

    /// Forms that work at any type: `if`, calls, field reads, map lookups,
    /// `case`, tuple positions.
    fn composite(&mut self, ty: &Ty, scope: &Scope, d: u32) -> Option<Expr> {
        let calls: Vec<usize> = (0..scope.fns.min(self.m.fns.len()))
            .filter(|f| !self.m.fns[*f].removed && self.m.fns[*f].concrete_signature().1.fits(ty))
            .collect();
        let fields: Vec<(usize, usize)> = self
            .m
            .records
            .iter()
            .enumerate()
            .flat_map(|(r, rec)| {
                rec.fields
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, t))| t.fits(ty))
                    .map(move |(f, _)| (r, f))
            })
            .collect();
        let map_value_ok = matches!(
            ty,
            Ty::Bool | Ty::Range(..) | Ty::Int | Ty::Enum(_) | Ty::Record(_)
        );
        let weights = [
            3,
            if calls.is_empty() { 0 } else { 5 },
            if fields.is_empty() { 0 } else { 2 },
            if map_value_ok { 2 } else { 0 },
            1,
        ];
        match self.rng.weighted(&weights) {
            0 => {
                let c = self.expr(&Ty::Bool, &scope.untyped(), d);
                let t = self.expr(ty, scope, d);
                let e = self.expr(ty, scope, d);
                Some(Expr::If(b(c), b(t), b(e)))
            }
            1 => {
                let f = *self.rng.pick(&calls);
                let decl = self.m.fns[f].clone();
                let (params, _) = decl.concrete_signature();
                let arg_scope = if decl.poly.is_some() {
                    scope.untyped()
                } else {
                    scope.typed()
                };
                let args = params.iter().map(|t| self.expr(t, &arg_scope, d)).collect();
                Some(Expr::Call(f, args))
            }
            2 => {
                let (r, f) = *self.rng.pick(&fields);
                let record = self.expr(&Ty::Record(r), &scope.untyped(), d);
                Some(Expr::Field(b(record), r, f))
            }
            3 => {
                let key = self.enum_ty();
                let Ty::Enum(e) = key else { unreachable!() };
                let value_ty = match ty {
                    Ty::Int => Ty::Range(0, 2),
                    other => other.clone(),
                };
                let map = self.expr(&Ty::map(key.clone(), value_ty), &scope.untyped(), d);
                let k = self.expr(&Ty::Enum(e), &scope.untyped(), d);
                Some(Expr::Index(b(map), b(k)))
            }
            _ => {
                let e = self.rng.below(self.m.enums.len());
                let scrutinee = self.expr(&Ty::Enum(e), &scope.untyped(), d);
                let n = self.m.enums[e].ctors.len();
                let arms = (0..n).map(|_| self.expr(ty, scope, d)).collect();
                Some(Expr::Case(b(scrutinee), e, arms))
            }
        }
    }

    fn bool_expr(&mut self, scope: &Scope, d: u32) -> Expr {
        let u = scope.untyped();
        match self.rng.weighted(&[3, 3, 3, 1, 3, 1, 2, 1, 1, 3]) {
            0 => {
                let ty = self.simple_ty();
                let op = if self.rng.chance(0.6) {
                    BinOp::Eq
                } else {
                    BinOp::Ne
                };
                let left = self.expr(&ty, &u, d);
                let right = self.expr(&ty, &u, d);
                Expr::bin(op, left, right)
            }
            1 => {
                let op = *self.rng.pick(&[BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge]);
                let left = self.expr(&Ty::Int, &u, d);
                let right = self.expr(&Ty::Int, &u, d);
                Expr::bin(op, left, right)
            }
            2 => {
                let ty = self.elem_ty();
                let op = if self.rng.chance(0.7) {
                    BinOp::In
                } else {
                    BinOp::NotIn
                };
                let item = self.expr(&ty, &u, d);
                let set = self.expr(&Ty::set(ty), &u, d);
                Expr::bin(op, item, set)
            }
            3 => {
                let ty = Ty::set(self.elem_ty());
                let left = self.expr(&ty, &u, d);
                let right = self.expr(&ty, &u, d);
                Expr::bin(BinOp::Subseteq, left, right)
            }
            4 => {
                let op = *self.rng.pick(&[BinOp::And, BinOp::Or, BinOp::Implies]);
                let left = self.expr(&Ty::Bool, &u, d);
                let right = self.expr(&Ty::Bool, &u, d);
                Expr::bin(op, left, right)
            }
            5 => Expr::Not(b(self.expr(&Ty::Bool, &u, d))),
            6 => {
                let ty = self.elem_ty();
                let domain = self.expr(&Ty::set(ty.clone()), &u, d);
                let binder = self.fresh("b");
                let body = self.expr(&Ty::Bool, &scope.with(&binder, &ty), d);
                Expr::Quant(self.rng.chance(0.5), binder, b(domain), b(body))
            }
            7 => {
                let ty = Ty::set(self.elem_ty());
                let set = self.expr(&ty, &u, d);
                Expr::Lib(Lib::SetIsEmpty, self.rng.chance(0.5), vec![set])
            }
            8 => {
                let ty = self.elem_ty();
                let list = self.expr(&Ty::list(ty.clone()), &u, d);
                let item = self.expr(&ty, &u, d);
                Expr::Lib(Lib::ListContains, self.rng.chance(0.5), vec![list, item])
            }
            _ => self
                .composite(&Ty::Bool, scope, d)
                .unwrap_or_else(|| self.leaf(&Ty::Bool, scope)),
        }
    }

    fn int_expr(&mut self, scope: &Scope, d: u32) -> Expr {
        let u = scope.untyped();
        match self.rng.weighted(&[3, 1, 2, 2, 1, 1, 3]) {
            0 => {
                let op = if self.rng.chance(0.5) {
                    BinOp::Add
                } else {
                    BinOp::Sub
                };
                let left = self.expr(&Ty::Int, &u, d);
                let right = self.expr(&Ty::Int, &u, d);
                Expr::bin(op, left, right)
            }
            1 => {
                let left = self.expr(&Ty::Range(0, 3), &u, d);
                let right = self.expr(&Ty::Range(0, 3), &u, d);
                Expr::bin(BinOp::Mul, left, right)
            }
            2 => {
                let left = self.expr(&Ty::Int, &u, d);
                Expr::bin(BinOp::Mod, left, Expr::Int(self.rng.range(2, 4)))
            }
            3 => {
                let ty = self.elem_ty();
                let collection = if self.rng.chance(0.6) {
                    self.expr(&Ty::set(ty), &u, d)
                } else {
                    self.expr(&Ty::list(ty), &u, d)
                };
                Expr::Size(b(collection))
            }
            4 => {
                let lib = if self.rng.chance(0.5) {
                    Lib::Min
                } else {
                    Lib::Max
                };
                let left = self.expr(&Ty::Int, &u, d);
                let right = self.expr(&Ty::Int, &u, d);
                Expr::Lib(lib, false, vec![left, right])
            }
            5 => Expr::Neg(b(self.expr(&Ty::Int, &u, d))),
            _ => self
                .composite(&Ty::Int, scope, d)
                .unwrap_or_else(|| self.leaf(&Ty::Int, scope)),
        }
    }

    fn range_expr(&mut self, lo: i64, hi: i64, scope: &Scope, d: u32) -> Expr {
        let u = scope.untyped();
        let ty = Ty::Range(lo, hi);
        match self.rng.weighted(&[3, 1, 3]) {
            0 => {
                let value = self.expr(&Ty::Int, &u, d);
                let wrapped = Expr::bin(BinOp::Mod, value, Expr::Int(hi - lo + 1));
                if lo == 0 {
                    wrapped
                } else {
                    Expr::bin(BinOp::Add, wrapped, Expr::Int(lo))
                }
            }
            1 => {
                let lib = if self.rng.chance(0.5) {
                    Lib::Min
                } else {
                    Lib::Max
                };
                let left = self.expr(&ty, &u, d);
                let right = self.expr(&ty, &u, d);
                Expr::Lib(lib, false, vec![left, right])
            }
            _ => self
                .composite(&ty, scope, d)
                .unwrap_or_else(|| self.leaf(&ty, scope)),
        }
    }

    fn record_expr(&mut self, r: usize, scope: &Scope, d: u32) -> Expr {
        let fields: Vec<Ty> = self.m.records[r]
            .fields
            .iter()
            .map(|(_, t)| t.clone())
            .collect();
        match self.rng.weighted(&[3, 2, 2]) {
            0 => {
                let typed = scope.typed();
                Expr::Record(r, fields.iter().map(|t| self.expr(t, &typed, d)).collect())
            }
            1 => {
                let base = self.expr(&Ty::Record(r), &scope.untyped(), d);
                let f = self.rng.below(fields.len());
                let value = self.expr(&fields[f], &scope.typed(), d);
                Expr::RecordWith(r, b(base), f, b(value))
            }
            _ => self
                .composite(&Ty::Record(r), scope, d)
                .unwrap_or_else(|| self.leaf(&Ty::Record(r), scope)),
        }
    }

    fn set_expr(&mut self, t: &Ty, scope: &Scope, d: u32) -> Expr {
        let u = scope.untyped();
        let set_ty = Ty::set(t.clone());
        let enum_elem = matches!(t, Ty::Enum(_));
        let range_elem = matches!(t, Ty::Range(..) | Ty::Int);
        let weights = [
            3,
            2,
            2,
            2,
            if enum_elem { 2 } else { 0 },
            if range_elem { 1 } else { 0 },
            if enum_elem { 1 } else { 0 },
            1,
            2,
        ];
        match self.rng.weighted(&weights) {
            0 => {
                let op = if self.rng.chance(0.6) {
                    BinOp::Union
                } else {
                    BinOp::Intersect
                };
                let left = self.expr(&set_ty, &u, d);
                let right = self.expr(&set_ty, &u, d);
                Expr::bin(op, left, right)
            }
            1 => {
                let domain = self.expr(&set_ty, &u, d);
                let binder = self.fresh("b");
                let body = self.expr(&Ty::Bool, &scope.with(&binder, t), d);
                Expr::Filter(binder, b(domain), b(body))
            }
            2 => {
                let source = self.elem_ty();
                let domain = self.expr(&Ty::set(source.clone()), &u, d);
                let binder = self.fresh("b");
                let value = self.expr(t, &scope.with(&binder, &source), d);
                Expr::Image(b(value), binder, b(domain))
            }
            3 => {
                let lib = if self.rng.chance(0.6) {
                    Lib::SetInsert
                } else {
                    Lib::SetRemove
                };
                let set = self.expr(&set_ty, &u, d);
                let item = self.expr(t, &u, d);
                Expr::Lib(lib, self.rng.chance(0.5), vec![set, item])
            }
            4 => {
                let Ty::Enum(e) = t else { unreachable!() };
                self.type_set(*e)
            }
            5 => match t {
                Ty::Range(lo, hi) => {
                    let a = self.rng.range(*lo, *hi);
                    let c = self.rng.range(a, *hi);
                    Expr::RangeSet(a, c)
                }
                _ => Expr::RangeSet(0, self.rng.range(0, 3)),
            },
            6 => {
                let value = match self.rng.below(2) {
                    0 => Ty::Bool,
                    _ => Ty::Range(0, 1),
                };
                let map = self.expr(&Ty::map(t.clone(), value), &u, d);
                Expr::Lib(Lib::MapKeys, self.rng.chance(0.7), vec![map])
            }
            7 => {
                let list = self.expr(&Ty::list(t.clone()), &u, d);
                Expr::Lib(Lib::ListToSet, self.rng.chance(0.5), vec![list])
            }
            _ => self
                .composite(&set_ty, scope, d)
                .unwrap_or_else(|| self.leaf(&set_ty, scope)),
        }
    }

    fn list_expr(&mut self, t: &Ty, scope: &Scope, d: u32) -> Expr {
        let u = scope.untyped();
        let list_ty = Ty::list(t.clone());
        match self.rng.weighted(&[2, 2, 2, 2, 1, 2, 2]) {
            0 => {
                let source = self.elem_ty();
                let domain = self.expr(&Ty::list(source.clone()), &u, d);
                let binder = self.fresh("b");
                let value = self.expr(t, &scope.with(&binder, &source), d);
                Expr::ListImage(b(value), binder, b(domain))
            }
            1 => {
                let domain = self.expr(&list_ty, &u, d);
                let binder = self.fresh("b");
                let body = self.expr(&Ty::Bool, &scope.with(&binder, t), d);
                Expr::ListFilter(binder, b(domain), b(body))
            }
            2 => {
                let list = self.expr(&list_ty, &u, d);
                if self.rng.chance(0.5) {
                    Expr::Slice(b(list), Some(1), None)
                } else {
                    Expr::Slice(b(list), None, Some(1))
                }
            }
            3 => {
                let left = self.expr(&list_ty, &u, d);
                let right = self.expr(&list_ty, &u, d);
                Expr::Slice(b(Expr::bin(BinOp::Add, left, right)), None, Some(2))
            }
            4 => {
                let set = self.expr(&Ty::set(t.clone()), &u, d);
                Expr::Slice(
                    b(Expr::Lib(Lib::SetToList, self.rng.chance(0.5), vec![set])),
                    None,
                    Some(2),
                )
            }
            5 => {
                let n = 1 + self.rng.below(2);
                Expr::ListLit((0..n).map(|_| self.expr(t, &u, d)).collect())
            }
            _ => self
                .composite(&list_ty, scope, d)
                .unwrap_or_else(|| self.leaf(&list_ty, scope)),
        }
    }

    fn map_expr(&mut self, k: &Ty, v: &Ty, scope: &Scope, d: u32) -> Expr {
        let u = scope.untyped();
        let map_ty = Ty::map(k.clone(), v.clone());
        let Ty::Enum(e) = *k else {
            unreachable!("map key {k:?}")
        };
        match self.rng.weighted(&[3, 2, 2]) {
            0 => {
                let binder = self.fresh("b");
                let value = self.expr(v, &scope.with(&binder, k), d);
                let domain = self.type_set(e);
                Expr::FromKeys(binder, b(domain), b(value))
            }
            1 => {
                let map = self.expr(&map_ty, &u, d);
                let key = self.expr(k, &u, d);
                let value = self.expr(v, &u, d);
                Expr::MapUpdate(b(map), b(key), b(value))
            }
            _ => self
                .composite(&map_ty, scope, d)
                .unwrap_or_else(|| self.leaf(&map_ty, scope)),
        }
    }
}
