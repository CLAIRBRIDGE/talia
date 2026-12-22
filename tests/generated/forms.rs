//! Equivalent forms of a generated model. A form is a list
//! of model rewrites plus a file layout; every form must keep acceptance,
//! outcomes and state counts. The rewrites here change the model data only;
//! the layouts are printed by printer.rs.

use crate::generated::model::*;
use crate::generated::printer::{Layout, renamed};
use crate::generated::rng::Rng;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transform {
    /// Every polymorphic fn printed generic if it was concrete, and back.
    Generic,
    /// Every call of a concrete fn replaced by its body.
    Inline,
    /// Guards, whole writes and safety property bodies moved into new fns.
    Extract,
    /// Every declared and bound name renamed.
    Rename,
}

impl Transform {
    pub const ALL: [Transform; 4] = [
        Transform::Generic,
        Transform::Inline,
        Transform::Extract,
        Transform::Rename,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Transform::Generic => "generic",
            Transform::Inline => "inline",
            Transform::Extract => "extract",
            Transform::Rename => "rename",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Form {
    pub transforms: Vec<Transform>,
    pub layout: Layout,
}

impl Form {
    pub fn base() -> Form {
        Form {
            transforms: vec![],
            layout: Layout::Single,
        }
    }

    pub fn name(&self) -> String {
        let mut parts: Vec<&str> = self.transforms.iter().map(|t| t.name()).collect();
        if self.layout != Layout::Single || parts.is_empty() {
            parts.push(
                if self.layout == Layout::Single && self.transforms.is_empty() {
                    "base"
                } else {
                    self.layout.name()
                },
            );
        }
        parts.join("+")
    }

    /// The form whose `name()` is `name`, e.g. `generic+rename+split_star`
    /// or `inst_maps` (the corpus stores forms by name).
    pub fn from_name(name: &str) -> Option<Form> {
        let mut form = Form::base();
        if name == "base" {
            return Some(form);
        }
        for part in name.split('+') {
            if let Some(t) = Transform::ALL.into_iter().find(|t| t.name() == part) {
                form.transforms.push(t);
            } else {
                form.layout = Layout::ALL.into_iter().find(|l| l.name() == part)?;
            }
        }
        (form.name() == name).then_some(form)
    }

    pub fn renames(&self) -> bool {
        self.transforms.contains(&Transform::Rename)
    }

    pub fn apply(&self, model: &Model) -> Model {
        let mut m = model.clone();
        for t in &self.transforms {
            match t {
                Transform::Generic => flip_generic(&mut m),
                Transform::Inline => inline(&mut m),
                Transform::Extract => extract(&mut m),
                Transform::Rename => rename(&mut m),
            }
        }
        m
    }

    fn compatible(&self) -> bool {
        // Extracted fns read state; the plain instance's properties sit outside
        // the instanced module and cannot call its fns.
        !(self.transforms.contains(&Transform::Extract) && self.layout == Layout::InstPlain)
    }
}

/// The forms checked for one seed; the base form comes first.
pub fn forms_for(seed: u64) -> Vec<Form> {
    let mut forms = vec![Form::base()];
    for t in Transform::ALL {
        forms.push(Form {
            transforms: vec![t],
            layout: Layout::Single,
        });
    }
    for layout in &Layout::ALL[1..] {
        forms.push(Form {
            transforms: vec![],
            layout: *layout,
        });
    }
    let mut rng = Rng::new(seed ^ 0x5EED_F0F0);
    let mut added = 0;
    let mut tries = 0;
    while added < 3 && tries < 30 {
        tries += 1;
        let mut transforms: Vec<Transform> = Transform::ALL
            .into_iter()
            .filter(|_| rng.chance(0.4))
            .collect();
        if transforms.is_empty() {
            transforms.push(*rng.pick(&Transform::ALL));
        }
        let layout = Layout::ALL[1 + rng.below(Layout::ALL.len() - 1)];
        let form = Form { transforms, layout };
        if form.compatible() && !forms.iter().any(|f| f.name() == form.name()) {
            forms.push(form);
            added += 1;
        }
    }
    if let Ok(filter) = std::env::var("TALIA_GEN_FORMS") {
        let wanted: Vec<&str> = filter.split(',').collect();
        forms.retain(|f| f.name() == "base" || wanted.iter().any(|w| f.name() == *w));
    }
    forms
}

fn flip_generic(m: &mut Model) {
    for f in &mut m.fns {
        if let Some(poly) = &mut f.poly {
            poly.generic = !poly.generic;
        }
    }
}

// ----- inline -----

fn inline(m: &mut Model) {
    let mut counter = 0usize;
    // fns only call earlier fns, so a bounded number of passes inlines everything.
    for _ in 0..=m.fns.len() {
        let fns = m.fns.clone();
        let mut changed = false;
        for e in exprs_mut(m) {
            e.walk_mut(&mut |node| {
                if let Expr::Call(f, args) = node {
                    let decl = &fns[*f];
                    if decl.poly.is_none() && !decl.removed {
                        let mut body = decl.body.clone();
                        freshen(&mut body, &mut counter);
                        let params: Vec<String> =
                            decl.params.iter().map(|(n, _)| n.clone()).collect();
                        let args = std::mem::take(args);
                        substitute(&mut body, &params, &args);
                        *node = body;
                        changed = true;
                    }
                }
            });
        }
        if !changed {
            break;
        }
    }
    for f in &mut m.fns {
        if f.poly.is_none() {
            f.removed = true;
        }
    }
}

/// Gives every binder inside `e` a new unique name.
fn freshen(e: &mut Expr, counter: &mut usize) {
    let binder = e.binder_mut().map(|name| {
        let old = name.clone();
        *counter += 1;
        let new = format!("in{counter}");
        *name = new.clone();
        (old, new)
    });
    match (binder, e) {
        (
            Some((old, new)),
            Expr::FromKeys(_, d, v)
            | Expr::Filter(_, d, v)
            | Expr::ListFilter(_, d, v)
            | Expr::Quant(_, _, d, v)
            | Expr::Image(v, _, d)
            | Expr::ListImage(v, _, d),
        ) => {
            freshen(d, counter);
            rename_local(v, &old, &new);
            freshen(v, counter);
        }
        (_, e) => {
            for child in e.children_mut() {
                freshen(child, counter);
            }
        }
    }
}

fn rename_local(e: &mut Expr, old: &str, new: &str) {
    e.walk_mut(&mut |node| {
        if let Expr::Local(name) = node
            && name == old
        {
            *name = new.to_string();
        }
    });
}

fn substitute(e: &mut Expr, params: &[String], args: &[Expr]) {
    match e {
        Expr::Local(name) => {
            if let Some(i) = params.iter().position(|p| p == name) {
                *e = args[i].clone();
            }
        }
        _ => {
            for child in e.children_mut() {
                substitute(child, params, args);
            }
        }
    }
}

// ----- extract -----

fn extract(m: &mut Model) {
    let mut new_fns: Vec<FnDecl> = Vec::new();
    let base = m.fns.len();
    let mut make = |body: Expr, ret: Ty, scope: &[(String, Ty)], new_fns: &mut Vec<FnDecl>| {
        let mut free = Vec::new();
        body.free_locals(&mut free);
        let params: Option<Vec<(String, Ty)>> = free
            .iter()
            .map(|name| {
                let ty = scope.iter().rev().find(|(n, _)| n == name)?.1.clone();
                Some((name.clone(), ty))
            })
            .collect();
        // A local with no binder (a minimizer candidate dropped it): leave the
        // expression where it is; the candidate is rejected anyway.
        let Some(params) = params else {
            return body;
        };
        let index = base + new_fns.len();
        new_fns.push(FnDecl {
            name: format!("ex{index}"),
            params,
            ret,
            body,
            poly: None,
            public: false,
            removed: false,
        });
        Expr::Call(index, free.into_iter().map(Expr::Local).collect())
    };
    let state_tys: Vec<Ty> = m.states.iter().map(|s| s.value_ty()).collect();
    fn walk(
        stmts: &mut [Stmt],
        scope: &mut Vec<(String, Ty)>,
        state_tys: &[Ty],
        new_fns: &mut Vec<FnDecl>,
        make: &mut impl FnMut(Expr, Ty, &[(String, Ty)], &mut Vec<FnDecl>) -> Expr,
    ) {
        let depth = scope.len();
        for stmt in stmts.iter_mut() {
            match stmt {
                Stmt::Require(e) => {
                    let body = std::mem::replace(e, Expr::Bool(true));
                    *e = make(body, Ty::Bool, scope, new_fns);
                }
                Stmt::Let(name, ty, _) => scope.push((name.clone(), ty.clone())),
                Stmt::Choose(binder, ty, _, inner) => {
                    scope.push((binder.clone(), ty.clone()));
                    walk(inner, scope, state_tys, new_fns, make);
                    scope.pop();
                }
                Stmt::When(c, then, otherwise) => {
                    let body = std::mem::replace(c, Expr::Bool(true));
                    *c = make(body, Ty::Bool, scope, new_fns);
                    walk(then, scope, state_tys, new_fns, make);
                    walk(otherwise, scope, state_tys, new_fns, make);
                }
                Stmt::Next(writes) => {
                    for w in writes.iter_mut() {
                        if let Write::Whole(s, e) = w {
                            let body = std::mem::replace(e, Expr::Bool(true));
                            *e = make(body, state_tys[*s].clone(), scope, new_fns);
                        }
                    }
                }
            }
        }
        scope.truncate(depth);
    }
    for a in m.actions.iter_mut().filter(|a| !a.removed) {
        let mut scope = a.params.clone();
        walk(&mut a.body, &mut scope, &state_tys, &mut new_fns, &mut make);
    }
    for p in m.props.iter_mut().filter(|p| !p.removed) {
        if matches!(p.kind, PropKind::Invariant | PropKind::Reach) {
            let body = std::mem::replace(&mut p.body, Expr::Bool(true));
            p.body = make(body, Ty::Bool, &[], &mut new_fns);
        }
    }
    m.fns.extend(new_fns);
}

// ----- rename -----

fn rename(m: &mut Model) {
    let r = |s: &mut String| *s = renamed(s);
    for e in &mut m.enums {
        r(&mut e.name);
        e.ctors.iter_mut().for_each(r);
    }
    for rec in &mut m.records {
        r(&mut rec.name);
        r(&mut rec.ctor);
        rec.fields.iter_mut().for_each(|(n, _)| r(n));
    }
    m.params.iter_mut().for_each(|p| r(&mut p.name));
    m.consts.iter_mut().for_each(|c| r(&mut c.name));
    for f in &mut m.fns {
        r(&mut f.name);
        f.params.iter_mut().for_each(|(n, _)| r(n));
    }
    m.deriveds.iter_mut().for_each(|d| r(&mut d.name));
    m.states.iter_mut().for_each(|s| r(&mut s.name));
    for a in &mut m.actions {
        r(&mut a.name);
        a.params.iter_mut().for_each(|(n, _)| r(n));
    }
    m.props.iter_mut().for_each(|p| r(&mut p.name));
    m.scenarios.iter_mut().for_each(|s| r(&mut s.name));
    m.specs.iter_mut().for_each(|s| r(&mut s.name));
    for e in exprs_mut(m) {
        e.walk_mut(&mut |node| {
            if let Expr::Local(name) = node {
                r(name);
            }
            if let Some(binder) = node.binder_mut() {
                r(binder);
            }
        });
    }
    fn init_binders(items: &mut [InitItem]) {
        for item in items {
            if let InitItem::Choose(binder, _, _, inner) = item {
                *binder = renamed(binder);
                init_binders(inner);
            }
        }
    }
    init_binders(&mut m.init);
    stmt_lists_mut(m, &mut |stmts| {
        for stmt in stmts.iter_mut() {
            match stmt {
                Stmt::Let(name, ..) | Stmt::Choose(name, ..) => *name = renamed(name),
                _ => {}
            }
        }
    });
}
