use super::ast::{Binder, Expr, Kind, Pattern, op_arg_refusal};
use super::load::Model;
use super::types::{Ty, Unifier};
use super::{Place, Refusal};
use std::collections::{BTreeMap, HashMap, HashSet};

pub type IResult<T> = Result<T, Refusal>;

#[derive(Clone)]
pub struct DefTy {
    pub params: Vec<Ty>,
    pub result: Ty,
    pub level: u8,
}

#[derive(Clone)]
pub struct Enum {
    pub name: String,
    pub members: Vec<String>,
}

pub enum Pending {
    Apply {
        f: Ty,
        args: Vec<Ty>,
        literal: Option<i64>,
        result: Ty,
        at: Place,
        key: Option<(*const Expr, bool)>,
    },
    Field {
        record: Ty,
        field: String,
        result: Ty,
        at: Place,
    },
    Tuple {
        var: Ty,
        items: Vec<Ty>,
        at: Place,
    },
    Domain {
        f: Ty,
        result: Ty,
        at: Place,
    },
    Flow {
        node: *const Expr,
        value: Ty,
        field: Ty,
        set: bool,
        at: Place,
    },
}

pub struct Infer<'m> {
    pub model: &'m Model,
    pub u: Unifier,
    pub node: HashMap<*const Expr, Ty>,
    pub pending_casts: Vec<(&'m Expr, &'m super::annot::AType, Ty, Ty)>,
    pub level: HashMap<*const Expr, u8>,
    pub vars: Vec<Ty>,
    pub consts: HashMap<usize, Ty>,
    pub defs: HashMap<String, DefTy>,
    pub enums: Vec<Enum>,
    pub lone: Vec<(String, String, Ty)>,
    pub(super) started: HashSet<String>,
    pub(super) in_progress: Vec<(String, DefTy)>,
    pub recursive: HashSet<String>,
    pub measures: HashMap<String, String>,
    pub(super) locals: Vec<(String, Ty, u8)>,
    pub pending: Vec<Pending>,
    pub shapes: Vec<(Ty, std::collections::BTreeSet<String>)>,
    pub coerce: HashMap<*const Expr, super::infer_opt::Coerce>,
    pub cast_coerce: HashMap<*const Expr, super::infer_opt::Coerce>,
    pub cast_input: HashMap<*const Expr, Ty>,
    pub nones: HashSet<String>,
    pub sums: Vec<super::infer_sum::SumTy>,
    pub force_keys: bool,
    pub plan: Option<std::rc::Rc<super::sumty::Plan>>,
    pub plan_expected: HashMap<*const Expr, Ty>,
    pub plan_read: HashMap<*const Expr, Ty>,
    pub plan_copy: HashMap<usize, (super::sumty::Conv, super::sumty::STy)>,
}

impl<'m> Infer<'m> {
    pub fn new(model: &'m Model) -> IResult<Self> {
        let mut infer = Self {
            model,
            u: Unifier::default(),
            node: HashMap::new(),
            level: HashMap::new(),
            vars: Vec::new(),
            consts: HashMap::new(),
            defs: HashMap::new(),
            enums: Vec::new(),
            lone: Vec::new(),
            started: HashSet::new(),
            in_progress: Vec::new(),
            recursive: HashSet::new(),
            measures: HashMap::new(),
            locals: Vec::new(),
            pending: Vec::new(),
            shapes: Vec::new(),
            coerce: HashMap::new(),
            cast_coerce: HashMap::new(),
            cast_input: HashMap::new(),
            nones: HashSet::new(),
            pending_casts: Vec::new(),
            sums: Vec::new(),
            force_keys: false,
            plan: None,
            plan_expected: HashMap::new(),
            plan_read: HashMap::new(),
            plan_copy: HashMap::new(),
        };
        for _ in &model.variables {
            let ty = infer.u.fresh();
            infer.vars.push(ty);
        }
        Ok(infer)
    }

    pub fn unify(&mut self, a: &Ty, b: &Ty, at: &Place) -> IResult<()> {
        if self.plan.is_some() {
            return self.agree(a, b, at);
        }
        self.u
            .unify(a, b)
            .map_err(|why| Refusal::unsupported(at.clone(), &format!("{why} (typing class T2)")))
    }

    pub(super) fn set_of(&mut self, ty: &Ty, at: &Place) -> IResult<Ty> {
        let element = self.u.fresh();
        self.unify(ty, &Ty::Set(Box::new(element.clone())), at)?;
        Ok(element)
    }

    pub fn bind(&mut self, binder: &'m Binder) -> IResult<(Ty, u8)> {
        let Some(domain) = &binder.domain else {
            return Err(Refusal::unsupported(
                binder.at.clone(),
                "an unbounded quantifier or CHOOSE (census Q2, CH5)",
            ));
        };
        let (set, level) = self.expr(domain)?;
        let element = self.set_of(&set, &binder.at)?;
        self.seed_binder(binder, &element)?;
        match &binder.pattern {
            Pattern::Name(name) => self.locals.push((name.clone(), element.clone(), 0)),
            Pattern::Tuple(names) => {
                let items: Vec<Ty> = names.iter().map(|_| self.u.fresh()).collect();
                self.unify(&element, &Ty::Tuple(items.clone()), &binder.at)?;
                for (name, ty) in names.iter().zip(items) {
                    self.locals.push((name.clone(), ty, 0));
                }
            }
        }
        Ok((element, level))
    }

    pub fn expr(&mut self, e: &'m Expr) -> IResult<(Ty, u8)> {
        if let Some(refusal) = &e.local_instance {
            return Err(refusal.clone());
        }
        let (ty, level) = crate::stack::maybe_grow(|| self.cast_expr(e))?;
        self.node.insert(e as *const Expr, ty.clone());
        self.level.insert(e as *const Expr, level);
        if self.plan.is_some() {
            return Ok((self.plan_node(e, ty)?, level));
        }
        Ok((ty, level))
    }

    fn bools(&mut self, items: &'m [Expr], at: &Place) -> IResult<u8> {
        let mut level = 0;
        for item in items {
            let (ty, item_level) = self.expr(item)?;
            self.unify(&ty, &Ty::Bool, at)?;
            level = level.max(item_level);
        }
        Ok(level)
    }

    pub(super) fn expr_inner(&mut self, e: &'m Expr) -> IResult<(Ty, u8)> {
        let at = &e.at;
        Ok(match &e.kind {
            Kind::Num(_) => (Ty::Int, 0),
            Kind::Str(_) => (Ty::Str, 0),
            Kind::Bool(_) => (Ty::Bool, 0),
            Kind::Name(name, args) => self.name(name, args, at)?,
            Kind::Through(..) => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    "a name through an INSTANCE with parameters or of a standard module (M!Op; census INST4)",
                ));
            }
            Kind::Unary(op, a) => self.unary(op, a, at)?,
            Kind::Binary(op, a, b) => self.binary(op, a, b, at)?,
            Kind::Junction(_, items) => (Ty::Bool, self.bools(items, at)?),
            Kind::Prime(a) => {
                let (ty, _) = self.expr(a)?;
                (ty, 2)
            }
            Kind::Apply(f, args) => {
                let (f_ty, mut level) = self.expr(f)?;
                self.settle()?;
                let f_ty = self.read_as(f, &f_ty, "a function");
                let mut arg_tys = Vec::new();
                for arg in args {
                    let (ty, arg_level) = self.expr(arg)?;
                    level = level.max(arg_level);
                    arg_tys.push(ty);
                }
                let literal = match args.as_slice() {
                    [
                        Expr {
                            kind: Kind::Num(value),
                            ..
                        },
                    ] => Some(*value),
                    _ => None,
                };
                let result = self.u.fresh();
                self.pending.push(Pending::Apply {
                    f: f_ty,
                    args: arg_tys,
                    literal,
                    result: result.clone(),
                    at: at.clone(),
                    key: (args.len() == 1).then(|| (&args[0] as *const Expr, false)),
                });
                (result, level)
            }
            Kind::Field(value, field) => {
                let (record, level) = self.expr(value)?;
                self.settle()?;
                if let Some(ty) = self.tag_field(e, &record, field)? {
                    return Ok((ty, level));
                }
                let record = self.read_as(value, &record, "a record");
                let result = self.u.fresh();
                self.pending.push(Pending::Field {
                    record,
                    field: field.clone(),
                    result: result.clone(),
                    at: at.clone(),
                });
                (result, level)
            }
            Kind::SetEnum(items) => {
                let element = self.u.fresh();
                let mut level = 0;
                for item in items {
                    let (ty, item_level) = self.expr(item)?;
                    self.unify(&element, &ty, &item.at)?;
                    level = level.max(item_level);
                }
                (Ty::Set(Box::new(element)), level)
            }
            Kind::SetFilter(binder, predicate) => {
                let (element, level) = self.bind(binder)?;
                let result = self.expr(predicate);
                self.locals
                    .truncate(self.locals.len() - binder_names(binder));
                let (ty, predicate_level) = result?;
                self.unify(&ty, &Ty::Bool, at)?;
                (Ty::Set(Box::new(element)), level.max(predicate_level))
            }
            Kind::SetMap(value, binders) => {
                let mut level = 0;
                let mut bound = 0;
                for binder in binders {
                    let (_, binder_level) = self.bind(binder)?;
                    level = level.max(binder_level);
                    bound += binder_names(binder);
                }
                let result = self.expr(value);
                self.locals.truncate(self.locals.len() - bound);
                let (ty, value_level) = result?;
                (Ty::Set(Box::new(ty)), level.max(value_level))
            }
            Kind::FnCons(binders, body) => self.function(binders, body, at)?,
            Kind::FnSet(domain, range) => {
                let (domain, l1) = self.expr(domain)?;
                let (range, l2) = self.expr(range)?;
                let key = self.set_of(&domain, at)?;
                let value = self.set_of(&range, at)?;
                let function = self.u.fresh();
                self.unify(&function, &Ty::Map(Box::new(key), Box::new(value)), at)?;
                (Ty::Set(Box::new(function)), l1.max(l2))
            }
            Kind::Record(fields) => {
                let mut types = BTreeMap::new();
                let mut level = 0;
                for (name, value) in fields {
                    let (ty, value_level) = self.expr(value)?;
                    level = level.max(value_level);
                    let ty = self.field_flow(value, ty, false);
                    if types.insert(name.clone(), ty).is_some() {
                        return Err(Refusal::syntax(
                            at.clone(),
                            &format!("the field {name} twice"),
                        ));
                    }
                }
                let record = self.u.fresh();
                self.shapes
                    .push((record.clone(), types.keys().cloned().collect()));
                self.unify(&record, &Ty::Record(types), at)?;
                (record, level)
            }
            Kind::RecordSet(fields) => {
                let mut types = BTreeMap::new();
                let mut level = 0;
                for (name, value) in fields {
                    let (ty, value_level) = self.expr(value)?;
                    level = level.max(value_level);
                    let element = self.set_of(&ty, &value.at)?;
                    types.insert(name.clone(), self.field_flow(value, element, true));
                }
                let record = self.u.fresh();
                self.shapes
                    .push((record.clone(), types.keys().cloned().collect()));
                self.unify(&record, &Ty::Record(types), at)?;
                (Ty::Set(Box::new(record)), level)
            }
            Kind::Except(f, updates) => self.except(f, updates, at)?,
            Kind::At => match self.locals.iter().rev().find(|(name, _, _)| name == "@") {
                Some((_, ty, level)) => (ty.clone(), *level),
                None => return Err(Refusal::syntax(at.clone(), "@ outside EXCEPT")),
            },
            Kind::Tuple(items) => {
                let mut types = Vec::new();
                let mut level = 0;
                for item in items {
                    let (ty, item_level) = self.expr(item)?;
                    types.push(ty);
                    level = level.max(item_level);
                }
                let var = self.u.fresh();
                self.pending.push(Pending::Tuple {
                    var: var.clone(),
                    items: types,
                    at: at.clone(),
                });
                (var, level)
            }
            Kind::If(c, a, b) => {
                let (c_ty, l1) = self.expr(c)?;
                self.unify(&c_ty, &Ty::Bool, &c.at)?;
                let (a_ty, l2) = self.expr(a)?;
                let (b_ty, l3) = self.expr(b)?;
                let level = l1.max(l2).max(l3);
                if let Some(ty) = self.coerce_branches(a, &a_ty, b, &b_ty) {
                    return Ok((ty, level));
                }
                self.unify(&a_ty, &b_ty, at)?;
                (a_ty, level)
            }
            Kind::Case(arms, other) => {
                let result = self.u.fresh();
                let mut level = 0;
                for (guard, value) in arms {
                    let (guard_ty, l1) = self.expr(guard)?;
                    self.unify(&guard_ty, &Ty::Bool, &guard.at)?;
                    let (value_ty, l2) = self.expr(value)?;
                    self.unify(&result, &value_ty, &value.at)?;
                    level = level.max(l1).max(l2);
                }
                if let Some(other) = other {
                    let (value_ty, l2) = self.expr(other)?;
                    self.unify(&result, &value_ty, &other.at)?;
                    level = level.max(l2);
                }
                (result, level)
            }
            Kind::Let(defs, body) => self.let_in(defs, body)?,
            Kind::Quant(_, binders, body) => {
                let mut level = 0;
                let mut bound = 0;
                for binder in binders {
                    let (_, binder_level) = self.bind(binder)?;
                    level = level.max(binder_level);
                    bound += binder_names(binder);
                }
                let result = self.expr(body);
                self.locals.truncate(self.locals.len() - bound);
                let (ty, body_level) = result?;
                self.unify(&ty, &Ty::Bool, at)?;
                (Ty::Bool, level.max(body_level))
            }
            Kind::Choose(binder, body) => {
                let (element, level) = self.bind(binder)?;
                let result = self.expr(body);
                self.locals
                    .truncate(self.locals.len() - binder_names(binder));
                let (ty, body_level) = result?;
                self.unify(&ty, &Ty::Bool, at)?;
                (element, level.max(body_level))
            }
            Kind::Unchanged(a) => {
                self.expr(a)?;
                (Ty::Bool, 2)
            }
            Kind::Enabled(a) => {
                let (ty, _) = self.expr(a)?;
                self.unify(&ty, &Ty::Bool, at)?;
                (Ty::Bool, 1)
            }
            Kind::Action(_, a, v) => {
                let (ty, _) = self.expr(a)?;
                self.unify(&ty, &Ty::Bool, at)?;
                self.expr(v)?;
                (Ty::Bool, 2)
            }
            Kind::Fair(_, v, a) => {
                self.expr(v)?;
                let (ty, _) = self.expr(a)?;
                self.unify(&ty, &Ty::Bool, at)?;
                (Ty::Bool, 3)
            }
            Kind::Always(a) | Kind::Eventually(a) => {
                let (ty, _) = self.expr(a)?;
                self.unify(&ty, &Ty::Bool, at)?;
                (Ty::Bool, 3)
            }
            Kind::Lambda(..) => {
                return Err(Refusal::unsupported(at.clone(), "LAMBDA (census OP4)"));
            }
            Kind::Unsupported(what) => return Err(Refusal::unsupported(at.clone(), what)),
            Kind::OpArg(symbol) => {
                return Err(Refusal::unsupported(at.clone(), &op_arg_refusal(symbol)));
            }
        })
    }
}

pub fn binder_names(binder: &Binder) -> usize {
    match &binder.pattern {
        Pattern::Name(_) => 1,
        Pattern::Tuple(names) => names.len(),
    }
}

pub(super) fn mentions(e: &Expr, name: &str) -> bool {
    const MARK: &str = "#free#";
    let mut copy = e.clone();
    let map = HashMap::from([(name.to_string(), MARK.to_string())]);
    super::instance::rename(&mut copy, &map, &mut Vec::new());
    format!("{:?}", copy.kind).contains(MARK)
}
