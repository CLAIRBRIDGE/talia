use super::super::ast::{Def, DefBody, Expr};
use super::Emitter;
use super::dom_scan::resolve;
use std::collections::{BTreeMap, HashMap};

#[derive(Clone)]
pub(super) enum Shape<'m> {
    Any,
    Fn(Vec<&'m Expr>, Box<Shape<'m>>),
    Rec(BTreeMap<String, Shape<'m>>),
    Elems(Option<&'m Expr>),
    Set(Box<Shape<'m>>),
    In(&'m Expr),
}

pub(super) struct Domains<'m> {
    pub(super) vars: Vec<Shape<'m>>,
    pub(super) params: HashMap<(String, usize), Vec<&'m Expr>>,
    pub(super) args: HashMap<String, Vec<Call<'m>>>,
}

pub(super) type Call<'m> = Option<(&'m [Expr], Locals<'m>, Option<&'m Def>)>;

pub(super) enum Write<'m> {
    Assign(&'m Expr, Locals<'m>, Option<&'m Def>),
    Member(&'m Expr, Locals<'m>, Option<&'m Def>),
}

pub(super) enum Source<'m> {
    Sets(Vec<&'m Expr>),
    Param(String, usize),
    Unknown,
}

#[derive(Default)]
pub(super) struct Scan<'m> {
    pub(super) writes: Vec<(usize, Write<'m>)>,
    pub(super) lost: Vec<usize>,
    pub(super) lost_all: bool,
    pub(super) calls: HashMap<(String, usize), Vec<Source<'m>>>,
    pub(super) init_seen: Vec<(String, Vec<Option<usize>>)>,
    pub(super) primed_params: Vec<(String, usize)>,
    pub(super) passes: Vec<((String, usize), Pass)>,
    pub(super) args: HashMap<String, Vec<Call<'m>>>,
}

pub(super) enum Pass {
    Var(usize),
    Param((String, usize)),
}

pub(super) type Locals<'m> = Vec<(&'m str, Vec<&'m Expr>)>;

impl<'m> Emitter<'m> {
    pub(super) fn domains(&self) -> &Domains<'m> {
        self.dom.get_or_init(|| self.compute_domains())
    }

    pub(super) fn param_sets(&self, def: &str, index: usize) -> Vec<&'m Expr> {
        self.domains()
            .params
            .get(&(def.to_string(), index))
            .cloned()
            .unwrap_or_default()
    }

    pub(super) fn var_shape(&self, variable: usize) -> Shape<'m> {
        self.domains().vars[variable].clone()
    }

    fn compute_domains(&self) -> Domains<'m> {
        let model = self.model;
        let mut scan = Scan::default();
        for def in model.defs.values() {
            let body = match &def.body {
                DefBody::Expr(body) | DefBody::Function(_, body) => body,
                DefBody::Instance(_) => continue,
            };
            let mut locals: Locals<'m> = Vec::new();
            if let DefBody::Function(binders, _) = &def.body {
                for binder in binders {
                    self.bind_names(binder, &mut locals, Some(def));
                }
            }
            self.scan(body, &mut locals, Some(def), &mut scan, 0);
        }
        for (_, assume) in &model.assumes {
            self.scan(assume, &mut Vec::new(), None, &mut scan, 0);
        }
        let mut init = Vec::new();
        if let Some(formula) = self.init_formula {
            self.init_sites(formula, &[], &mut init, &mut scan, 0);
        }
        let mut primed = std::mem::take(&mut scan.primed_params);
        let mut done: Vec<(String, usize)> = Vec::new();
        while let Some(key) = primed.pop() {
            if done.contains(&key) {
                continue;
            }
            for (to, pass) in &scan.passes {
                if *to == key {
                    match pass {
                        Pass::Var(variable) => scan.lost.push(*variable),
                        Pass::Param(outer) => primed.push(outer.clone()),
                    }
                }
            }
            done.push(key);
        }
        let mut params = HashMap::new();
        for key in scan.calls.keys() {
            if let Some(sets) = resolve(&scan.calls, key, &mut Vec::new()) {
                params.insert(key.clone(), sets);
            }
        }
        let vars = self.fixed_shapes(&init, &scan, &params);
        Domains {
            vars,
            params,
            args: std::mem::take(&mut scan.args),
        }
    }

    fn fixed_shapes(
        &self,
        init: &[(usize, Write<'m>)],
        scan: &Scan<'m>,
        params: &HashMap<(String, usize), Vec<&'m Expr>>,
    ) -> Vec<Shape<'m>> {
        let count = self.model.variables.len();
        let unknown = vec![Shape::Any; count];
        let mut shapes: Vec<Shape<'m>> = (0..count)
            .map(|variable| {
                if scan.lost_all || scan.lost.contains(&variable) {
                    return Shape::Any;
                }
                let mut sites = init.iter().filter(|(known, _)| *known == variable);
                let Some((_, first)) = sites.next() else {
                    return Shape::Any;
                };
                let mut shape = self.write_shape(first, &unknown, params);
                for (_, site) in sites {
                    shape = self.meet(&shape, &self.write_shape(site, &unknown, params));
                }
                shape
            })
            .collect();
        for _ in 0..16 {
            let mut next = shapes.clone();
            for (variable, site) in &scan.writes {
                next[*variable] =
                    self.meet(&next[*variable], &self.write_shape(site, &shapes, params));
            }
            if next.iter().zip(&shapes).all(|(a, b)| self.shape_eq(a, b)) {
                return shapes;
            }
            shapes = next;
        }
        vec![Shape::Any; count]
    }

    fn write_shape(
        &self,
        site: &Write<'m>,
        olds: &[Shape<'m>],
        params: &HashMap<(String, usize), Vec<&'m Expr>>,
    ) -> Shape<'m> {
        let (Write::Assign(e, bound, def) | Write::Member(e, bound, def)) = site;
        let mut all: Locals<'m> = Vec::new();
        if let Some(def) = def {
            for (index, (param, _)) in def.params.iter().enumerate() {
                if let Some(sets) = params.get(&(def.name.clone(), index)) {
                    all.push((param.as_str(), sets.clone()));
                }
            }
        }
        all.extend(bound.iter().cloned());
        match site {
            Write::Assign(..) => self.shape_of(e, olds, &all, None, 0),
            Write::Member(..) => self.element_shape(e, olds, &all, 0),
        }
    }
}
