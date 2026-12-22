use super::super::ast::{Binder, Expr, Kind, Pattern};
use super::super::load::Model;
use super::super::{Place, Refusal};
use super::decl::Tables;
use super::graph::{Cls, Graph, Need, NodeId, React};
use super::ty::{Head, STy};
use std::collections::{HashMap, HashSet};

pub type R<T> = Result<T, Refusal>;

pub fn id(e: &Expr) -> NodeId {
    e as *const Expr as usize
}

#[derive(Clone, Debug)]
pub struct DefCls {
    pub params: Vec<Cls>,
    pub result: Cls,
}

pub struct Gen<'m> {
    pub model: &'m Model,
    pub tables: &'m Tables,
    pub g: Graph,
    pub nodes: HashMap<NodeId, (Cls, &'m Expr)>,
    pub vars: Vec<Cls>,
    pub defs: HashMap<String, DefCls>,
    pub(super) started: HashMap<String, DefCls>,
    pub(super) locals: Vec<(String, Cls)>,
    pub(super) primed_params: HashSet<(String, usize)>,
    pub(super) init_writes: HashSet<NodeId>,
    pub(super) current: Vec<String>,
    pub uses: HashMap<NodeId, String>,
    pub lets: Vec<(String, Place, Cls)>,
    depth: usize,
    pub deepest: usize,
    pub infinite: HashSet<NodeId>,
    pub binders: HashMap<usize, Cls>,
    pub field_of: HashMap<NodeId, NodeId>,
    pub read_parts: HashMap<NodeId, Cls>,
    pub lazy_reads: HashMap<NodeId, &'static str>,
    pub(super) read_domains: Vec<(&'m Expr, Vec<Option<usize>>)>,
    pub(super) prime_depth: usize,
    pub(super) param_uses: HashMap<NodeId, (String, usize)>,
    pub(super) call_args: HashMap<String, Vec<&'m [Expr]>>,
    pub(super) let_uses: HashMap<NodeId, &'m Expr>,
    pub(super) let_values: Vec<(usize, &'m Expr)>,
    pub dominated: HashSet<NodeId>,
}

pub fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Gen<'m> {
    pub fn new(model: &'m Model, tables: &'m Tables) -> Self {
        let mut g = Graph::new(tables);
        let vars = (0..model.variables.len())
            .map(|index| match &tables.vars[index] {
                Some((ty, at)) => g.freeze(ty, at),
                None => g.fresh(),
            })
            .collect();
        Self {
            model,
            tables,
            g,
            nodes: HashMap::new(),
            vars,
            defs: HashMap::new(),
            started: HashMap::new(),
            locals: Vec::new(),
            primed_params: HashSet::new(),
            init_writes: HashSet::new(),
            current: Vec::new(),
            uses: HashMap::new(),
            lets: Vec::new(),
            depth: 0,
            deepest: 0,
            infinite: HashSet::new(),
            binders: HashMap::new(),
            field_of: HashMap::new(),
            read_parts: HashMap::new(),
            lazy_reads: HashMap::new(),
            read_domains: Vec::new(),
            prime_depth: 0,
            param_uses: HashMap::new(),
            call_args: HashMap::new(),
            let_uses: HashMap::new(),
            let_values: Vec::new(),
            dominated: HashSet::new(),
        }
    }

    pub fn expr(&mut self, e: &'m Expr) -> R<Cls> {
        if let Some(refusal) = &e.local_instance {
            return Err(refusal.clone());
        }
        self.depth += 1;
        self.deepest = self.deepest.max(self.depth);
        let c = crate::stack::maybe_grow(|| self.inner(e));
        self.depth -= 1;
        let c = c?;
        self.nodes.insert(id(e), (c, e));
        let mut seen = c;
        for (index, cast) in e.casts.iter().enumerate() {
            let ty = self.tables.aty(cast)?;
            let frozen = self.g.freeze(&ty, &cast.at);
            if index == 0 {
                self.g.flow(c, frozen, &e.at, Some(id(e)));
            } else {
                self.g.eq(seen, frozen, &cast.at);
            }
            seen = frozen;
        }
        Ok(seen)
    }

    pub fn seed(&mut self, ty: &STy, at: &Place) -> Cls {
        self.g.seed(ty, at)
    }

    pub fn need(&mut self, e: &Expr, c: Cls, head: Head) -> Vec<Cls> {
        if self.prime_depth == 0 && self.dominated_by_domain(e) {
            self.dominated.insert(id(e));
        }
        let comps = self.g.ensure(c, head.clone(), &e.at);
        if head.arity() > 0 {
            self.g.reacts.push(React::Read {
                cls: c,
                head: head.clone(),
                comps: comps.clone(),
                at: e.at.clone(),
            });
        }
        self.g.add_read(id(e), c, Need::Head(head), &e.at, None);
        comps
    }

    pub(super) fn local(&self, name: &str) -> Option<Cls> {
        self.locals
            .iter()
            .rev()
            .find(|(known, _)| known == name)
            .map(|(_, c)| *c)
    }

    pub fn bind(&mut self, binder: &'m Binder) -> R<Cls> {
        let Some(domain) = &binder.domain else {
            return refuse(
                &binder.at,
                "an unbounded quantifier or CHOOSE (census Q2, CH5)",
            );
        };
        let set = self.expr(domain)?;
        let elem = self.need(domain, set, Head::Set)[0];
        self.binders.insert(binder as *const Binder as usize, elem);
        match &binder.pattern {
            Pattern::Name(name) => self.locals.push((name.clone(), elem)),
            Pattern::Tuple(names) => {
                let items = self.g.ensure(elem, Head::Tuple(names.len()), &binder.at);
                for (name, item) in names.iter().zip(items) {
                    self.locals.push((name.clone(), item));
                }
            }
        }
        if self.prime_depth == 0 {
            let names = Self::names(binder);
            let bindings = self.bindings(domain, self.locals.len() - names);
            self.read_domains.push((domain, bindings));
        }
        Ok(elem)
    }

    fn dominated_by_domain(&self, e: &Expr) -> bool {
        let bindings = self.bindings(e, self.locals.len());
        self.read_domains.iter().any(|(domain, known)| {
            !std::ptr::eq(*domain, e) && self.same_value(domain, e, 0) && *known == bindings
        })
    }

    fn bindings(&self, e: &Expr, scope: usize) -> Vec<Option<usize>> {
        let mut out = Vec::new();
        let mut stack = vec![e];
        while let Some(node) = stack.pop() {
            if let Kind::Name(name, _) = &node.kind {
                out.push(
                    self.locals[..scope]
                        .iter()
                        .rposition(|(known, _)| known == name),
                );
            }
            let mut children = super::relgen_ops::children(node);
            children.reverse();
            stack.extend(children);
        }
        out
    }

    fn same_value(&self, a: &Expr, b: &Expr, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        let all = |x: &[Expr], y: &[Expr]| {
            x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|(x, y)| self.same_value(x, y, depth + 1))
        };
        match (&a.kind, &b.kind) {
            (Kind::Num(x), Kind::Num(y)) => x == y,
            (Kind::Str(x), Kind::Str(y)) => x == y,
            (Kind::Name(x, xs), Kind::Name(y, ys)) if x == y => {
                if xs.is_empty() && ys.is_empty() {
                    return true;
                }
                all(xs, ys)
            }
            (Kind::Apply(f, xs), Kind::Apply(g, ys)) => {
                self.same_value(f, g, depth + 1) && all(xs, ys)
            }
            (Kind::Field(r, x), Kind::Field(s, y)) => x == y && self.same_value(r, s, depth + 1),
            _ => false,
        }
    }

    pub(super) fn shifted(&mut self, e: &'m Expr) -> R<Cls> {
        self.prime_depth += 1;
        let result = self.expr(e);
        self.prime_depth -= 1;
        result
    }

    pub(super) fn names(binder: &Binder) -> usize {
        match &binder.pattern {
            Pattern::Name(_) => 1,
            Pattern::Tuple(names) => names.len(),
        }
    }

    pub fn slot(&mut self, parts: &[&'m Expr]) -> R<Cls> {
        let slot = self.g.fresh();
        for part in parts {
            let c = self.expr(part)?;
            self.g.flow(c, slot, &part.at, Some(id(part)));
        }
        Ok(slot)
    }

    fn inner(&mut self, e: &'m Expr) -> R<Cls> {
        let at = &e.at;
        Ok(match &e.kind {
            Kind::Num(_) => self.seed(&STy::Int, at),
            Kind::Str(_) => self.seed(&STy::Str, at),
            Kind::Bool(_) => self.seed(&STy::Bool, at),
            Kind::Name(name, args) => self.name(e, name, args)?,
            Kind::Prime(inner) => self.shifted(inner)?,
            Kind::Unary(op, a) => self.unary(e, op, a)?,
            Kind::Binary(op, a, b) => self.binary(e, op, a, b)?,
            Kind::Junction(_, items) => {
                for item in items {
                    self.expr(item)?;
                }
                self.seed(&STy::Bool, at)
            }
            Kind::Apply(f, args) => {
                let fc = self.expr(f)?;
                let mut classes = Vec::new();
                for arg in args {
                    classes.push((self.expr(arg)?, id(arg)));
                }
                let result = self.g.fresh();
                self.g.reacts.push(React::Apply {
                    f: fc,
                    args: classes,
                    result,
                    at: at.clone(),
                });
                self.g
                    .add_read(id(f), fc, Need::Head(Head::Map), &f.at, None);
                result
            }
            Kind::Field(value, field) => {
                let rec = self.expr(value)?;
                self.field_of.insert(id(value), id(e));
                let result = self.g.fresh();
                self.g.reacts.push(React::Field {
                    rec,
                    field: field.clone(),
                    result,
                    at: at.clone(),
                    node: id(value),
                });
                result
            }
            Kind::SetEnum(items) => {
                let slot = self.g.fresh();
                let elem = self.g.ensure(slot, Head::Set, at)[0];
                for item in items {
                    let c = self.expr(item)?;
                    self.g.flow(c, elem, &item.at, Some(id(item)));
                }
                slot
            }
            Kind::FnCons(binders, body) => self.function(binders, body, at)?,
            Kind::FnSet(domain, range) => {
                let (dc, rc) = (self.expr(domain)?, self.expr(range)?);
                self.lazy_reads.insert(id(domain), "the domain of [S -> T]");
                self.lazy_reads.insert(id(range), "the range of [S -> T]");
                let de = self.need(domain, dc, Head::Set)[0];
                let re = self.need(range, rc, Head::Set)[0];
                let (key, value) = (self.g.fresh(), self.g.fresh());
                self.g.flow(de, key, &domain.at, None);
                self.g.flow(re, value, &range.at, None);
                let map = self.g.with_head(Head::Map, vec![key, value], at);
                self.g.with_head(Head::Set, vec![map], at)
            }
            Kind::Record(fields) => self.record(fields, at, false)?,
            Kind::RecordSet(fields) => {
                let record = self.record(fields, at, true)?;
                self.g.with_head(Head::Set, vec![record], at)
            }
            Kind::Except(f, updates) => self.except(f, updates, at)?,
            Kind::At => match self.local("@") {
                Some(c) => c,
                None => return Err(Refusal::syntax(at.clone(), "@ outside EXCEPT")),
            },
            Kind::Tuple(items) => {
                let mut classes = Vec::new();
                for item in items {
                    classes.push(self.expr(item)?);
                }
                let tuple = self.g.fresh();
                self.g.tuples.push((tuple, classes, at.clone()));
                tuple
            }
            Kind::If(c, a, b) => {
                self.expr(c)?;
                self.slot(&[&**a, &**b])?
            }
            Kind::Let(defs, body) => self.let_in(defs, body)?,
            Kind::Quant(_, binders, body) => {
                let mark = self.read_domains.len();
                let mut bound = 0;
                for binder in binders {
                    self.bind(binder)?;
                    bound += Self::names(binder);
                }
                let result = self.expr(body);
                self.locals.truncate(self.locals.len() - bound);
                self.read_domains.truncate(mark);
                result?;
                self.seed(&STy::Bool, at)
            }
            Kind::Choose(binder, body) => {
                let mark = self.read_domains.len();
                let elem = self.bind(binder)?;
                let result = self.expr(body);
                self.locals
                    .truncate(self.locals.len() - Self::names(binder));
                self.read_domains.truncate(mark);
                result?;
                elem
            }
            Kind::Unchanged(a) => {
                self.shifted(a)?;
                self.seed(&STy::Bool, at)
            }
            Kind::Enabled(a) => {
                self.expr(a)?;
                self.seed(&STy::Bool, at)
            }
            Kind::Always(a) | Kind::Eventually(a) => {
                self.shifted(a)?;
                self.seed(&STy::Bool, at)
            }
            Kind::Action(_, a, v) => {
                self.expr(a)?;
                self.shifted(v)?;
                self.seed(&STy::Bool, at)
            }
            Kind::Fair(_, v, a) => {
                self.shifted(a)?;
                self.shifted(v)?;
                self.seed(&STy::Bool, at)
            }
            Kind::SetFilter(..) | Kind::SetMap(..) | Kind::Case(..) => {
                return refuse(
                    at,
                    "this form (not supported yet for a model that declares a sum)",
                );
            }
            Kind::Through(..) => {
                return refuse(
                    at,
                    "a name through an INSTANCE with parameters or of a standard module (M!Op; census INST4)",
                );
            }
            Kind::Lambda(..) => return refuse(at, "LAMBDA (census OP4)"),
            Kind::Unsupported(what) => return refuse(at, what),
            Kind::OpArg(symbol) => return refuse(at, &super::super::ast::op_arg_refusal(symbol)),
        })
    }
}
