mod action;
mod binary;
mod choose;
mod constant;
mod decls;
mod dom_keys;
mod dom_param;
mod dom_scan;
mod dom_sets;
mod dom_shape;
mod domains;
mod early;
mod empty;
mod expr;
mod fails;
mod fair;
mod fn_named;
pub use fn_named::disable_choose_points;
mod fn_points;
mod group;
mod init_set;
mod lift;
mod measure;
mod native;
mod opt;
mod opt_subset;
mod place;
mod plain_live;
mod prop_admit;
mod prop_fair;
mod prop_frame;
mod prop_walk;
mod props;
mod records;
mod refs;
mod seqs;
pub(super) mod stmt;
pub(super) mod stops;
mod tag;
mod vars;

use super::ast::{Def, Expr};
use super::infer::Infer;
use super::load::Model;
use super::names::Names;
use super::types::Ty;
use super::{Import, Place, Refusal};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

pub type R<T> = Result<T, Refusal>;

#[derive(Clone)]
pub enum Bind<'m> {
    Name(String, Vec<&'m Expr>),
    Macro(&'m Expr, Env<'m>),
    Function(&'m Def, Env<'m>),
    At(String),
    Lifted(String, String),
    Guard(&'m Expr),
}

pub struct Frame<'m> {
    name: String,
    bind: Bind<'m>,
    parent: Env<'m>,
}

pub type Env<'m> = Option<Rc<Frame<'m>>>;

pub fn bind<'m>(env: &Env<'m>, name: &str, bind: Bind<'m>) -> Env<'m> {
    Some(Rc::new(Frame {
        name: name.into(),
        bind,
        parent: env.clone(),
    }))
}

pub fn lookup<'a, 'm>(env: &'a Env<'m>, name: &str) -> Option<&'a Bind<'m>> {
    let mut frame = env.as_ref();
    while let Some(current) = frame {
        if current.name == name {
            return Some(&current.bind);
        }
        frame = current.parent.as_ref();
    }
    None
}

pub struct Emitter<'m> {
    pub model: &'m Model,
    pub inf: Infer<'m>,
    pub names: Names,
    pub global: HashMap<String, String>,
    pub enum_names: Vec<String>,
    pub ctor: HashMap<String, String>,
    pub records: Vec<(Ty, String)>,
    pub scope: Vec<String>,
    pub domains: HashMap<String, String>,
    pub bound_types: HashMap<String, Ty>,
    pub needed: BTreeSet<String>,
    pub force_derived: BTreeSet<String>,
    pub invoked: BTreeMap<String, Vec<Vec<Option<String>>>>,
    pub enabled_actions: BTreeSet<String>,
    pub step_def: Option<String>,
    pub step_formula: Option<&'m Expr>,
    pub named_groups: Vec<(String, Place)>,
    pub written: BTreeSet<String>,
    pub uses: Option<BTreeSet<String>>,
    pub used_consts: BTreeSet<usize>,
    pub function_set: Option<String>,
    pub proven: Vec<*const Expr>,
    pub plain_live: bool,
    pub init_formula: Option<&'m Expr>,
    dom: std::cell::OnceCell<domains::Domains<'m>>,
    pub fns: fn_points::Fns,
    pub pfair: prop_fair::FairState<'m>,
    pub out: Out,
}

#[derive(Default)]
pub struct Out {
    pub defs: BTreeMap<usize, String>,
    pub def_uses: BTreeMap<usize, (String, BTreeSet<String>)>,
    pub actions: BTreeMap<usize, String>,
    pub states: Vec<String>,
    pub init: String,
    pub step: String,
    pub properties: Vec<(String, &'static str, String)>,
    pub assumes: Vec<String>,
    pub spec: Vec<String>,
    pub property_names: Vec<(String, String)>,
    pub property_text: Vec<String>,
    pub notes: Vec<String>,
    pub members: Vec<(String, Place)>,
    pub fillers: std::cell::RefCell<Vec<(String, Place)>>,
    pub warnings: Vec<super::Warning>,
    pub assume_names: Vec<(String, String, Place)>,
}

pub fn emit(model: &Model) -> R<Import> {
    let inf = Infer::new(model)?;
    let mut emitter = Emitter {
        model,
        inf,
        names: Names::default(),
        global: HashMap::new(),
        enum_names: Vec::new(),
        ctor: HashMap::new(),
        records: Vec::new(),
        scope: Vec::new(),
        domains: HashMap::new(),
        bound_types: HashMap::new(),
        needed: BTreeSet::new(),
        force_derived: BTreeSet::new(),
        invoked: BTreeMap::new(),
        enabled_actions: BTreeSet::new(),
        step_def: None,
        step_formula: None,
        named_groups: Vec::new(),
        written: BTreeSet::new(),
        uses: None,
        used_consts: BTreeSet::new(),
        function_set: None,
        proven: Default::default(),
        plain_live: false,
        init_formula: None,
        dom: std::cell::OnceCell::new(),
        fns: Default::default(),
        pfair: Default::default(),
        out: Out {
            notes: model.notes.clone(),
            warnings: model.warnings.clone(),
            ..Out::default()
        },
    };
    emitter.run()
}

impl<'m> Emitter<'m> {
    fn run(&mut self) -> R<Import> {
        if self.model.variables.is_empty() {
            return self.run_constant();
        }
        let parts = self.spec_parts()?;
        super::cast_target::check(self.model, [parts.init, parts.next])?;
        self.init_formula = Some(parts.init);
        self.inf.pre_options()?;
        self.infer_roots(&parts)?;
        self.inf.apply_annotations()?;
        self.inf.solve()?;
        self.name_enums()?;
        super::measure_unused::check(&self.inf)?;
        self.name_rule_tr2()?;
        self.note_rule_tr1()?;
        self.name_globals();
        self.name_records()?;
        self.translate(&parts)?;
        let mut import = self.assemble()?;
        import.origins = self.origins(&parts);
        Ok(import)
    }

    fn origins(&self, parts: &props::Parts<'m>) -> Vec<(String, String, Place)> {
        let init = match &parts.init.kind {
            super::ast::Kind::Name(name, args) if args.is_empty() => self
                .model
                .def_named(name)
                .map(|def| (name.clone(), def.at.clone())),
            _ => None,
        }
        .unwrap_or_else(|| ("Init".to_string(), parts.init.at.clone()));
        let mut origins = vec![("init".to_string(), init.0, init.1)];
        for (order, name) in self.model.def_order.iter().enumerate() {
            if self.written.contains(&format!("action {name}"))
                && self.out.actions.contains_key(&order)
            {
                let at = self.model.defs[name].at.clone();
                origins.push((self.global[name].clone(), name.clone(), at));
            }
        }
        for (name, talia) in &self.out.property_names {
            if let Some(def) = self.model.def_named(name) {
                origins.push((talia.clone(), name.clone(), def.at.clone()));
            }
        }
        origins
    }

    pub fn ty_of(&self, e: &Expr) -> Ty {
        match self.inf.node.get(&(e as *const Expr)) {
            Some(ty) => self.inf.u.resolve(ty),
            None => Ty::Var(usize::MAX),
        }
    }

    pub fn ty_read(&self, e: &Expr) -> Ty {
        match (self.ty_of(e), self.inf.coerce.get(&(e as *const Expr))) {
            (Ty::Opt(payload), Some(super::infer_opt::Coerce::Unwrap(_))) => *payload,
            (Ty::Sum(_), Some(super::infer_opt::Coerce::SumRead(sum, ctor))) => {
                self.inf.sums[*sum].ctors[*ctor].1.clone()
            }
            (ty, _) => ty,
        }
    }

    pub fn level_of(&self, e: &Expr) -> u8 {
        self.inf
            .level
            .get(&(e as *const Expr))
            .copied()
            .unwrap_or(0)
    }

    pub fn ty_text(&self, ty: &Ty, at: &Place) -> R<String> {
        let ty = self.inf.u.resolve(ty);
        Ok(match &ty {
            Ty::Var(_) => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    "a value whose type inference cannot tell (typing class T1 or T2)",
                ));
            }
            Ty::Int => "Int".into(),
            Ty::Bool => "Bool".into(),
            Ty::Str => "String".into(),
            Ty::Enum(index) => self.enum_names[*index].clone(),
            Ty::Set(inner) => format!("Set({})", self.ty_text(inner, at)?),
            Ty::Seq(inner) => format!("List({})", self.ty_text(inner, at)?),
            Ty::Opt(inner) => format!("Option({})", self.ty_text(inner, at)?),
            Ty::Sum(index) => self.inf.sums[*index].name.clone(),
            Ty::Map(key, value) => format!(
                "Map({}, {})",
                self.ty_text(key, at)?,
                self.ty_text(value, at)?
            ),
            Ty::Tuple(items) => {
                let items: R<Vec<String>> =
                    items.iter().map(|item| self.ty_text(item, at)).collect();
                format!("({})", items?.join(", "))
            }
            Ty::Record(_) => self.record_name(&ty, at)?,
        })
    }

    pub fn record_name(&self, ty: &Ty, at: &Place) -> R<String> {
        self.records
            .iter()
            .find(|(known, _)| known == ty)
            .map(|(_, name)| name.clone())
            .ok_or_else(|| {
                Refusal::unsupported(
                    at.clone(),
                    "a record whose field types inference cannot tell",
                )
            })
    }

    fn name_enums(&mut self) -> R<()> {
        for index in 0..self.inf.enums.len() {
            let root = self.inf.u.enum_root(index);
            if root != index {
                let members = std::mem::take(&mut self.inf.enums[index].members);
                for member in members {
                    if !self.inf.enums[root].members.contains(&member) {
                        self.inf.enums[root].members.push(member);
                    }
                }
            }
        }
        let lone = std::mem::take(&mut self.inf.lone);
        let mut own: Vec<(Ty, usize)> = Vec::new();
        for (constant, value, ty) in &lone {
            let at = self.constant_place(constant);
            match self.inf.u.head(ty) {
                Ty::Enum(index) => {
                    let members = &mut self.inf.enums[index].members;
                    if !members.contains(value) {
                        members.push(value.clone());
                    }
                }
                Ty::Var(_) => {
                    let resolved = self.inf.u.head(ty);
                    if let Some((_, index)) = own.iter().find(|(known, _)| *known == resolved) {
                        let members = &mut self.inf.enums[*index].members;
                        if !members.contains(value) {
                            members.push(value.clone());
                        }
                    } else {
                        self.inf.enums.push(super::infer::Enum {
                            name: constant.clone(),
                            members: vec![value.clone()],
                        });
                        let index = self.inf.enums.len() - 1;
                        own.push((resolved, index));
                    }
                }
                other => {
                    return Err(Refusal::unsupported(
                        at,
                        &format!(
                            "the model value {value} is used as {} (typing class T2, rule TY4)",
                            self.inf.u.describe(&other)
                        ),
                    ));
                }
            }
        }
        for (ty, index) in own {
            self.inf
                .unify(&ty, &Ty::Enum(index), &self.model.root_place.clone())?;
        }
        self.inf.lone = lone;
        for index in 0..self.inf.enums.len() {
            for member in self.inf.enums[index].members.clone() {
                let ctor = super::names::pascal(&member);
                if !self.names.constructor(&ctor) {
                    return Err(Refusal::unsupported(
                        self.model.root_place.clone(),
                        &format!(
                            "the model value {member} gives the Talia name {ctor}, which another name has"
                        ),
                    ));
                }
                self.ctor.insert(member, ctor);
            }
        }
        for index in 0..self.inf.enums.len() {
            let root = self.inf.u.enum_root(index);
            let name = if root == index {
                self.names.type_name(&self.inf.enums[index].name)
            } else {
                self.enum_names[root].clone()
            };
            self.enum_names.push(name);
        }
        Ok(())
    }

    fn constant_place(&self, constant: &str) -> Place {
        self.model
            .constants
            .iter()
            .find(|(name, _, _)| name == constant)
            .map(|(_, _, at)| at.clone())
            .unwrap_or_else(|| self.model.root_place.clone())
    }

    fn name_globals(&mut self) {
        for (name, _, _) in &self.model.constants {
            let talia = self.names.global(name);
            self.global.insert(name.clone(), talia);
        }
        for (name, _) in &self.model.variables {
            let talia = self.names.global(name);
            self.global.insert(name.clone(), talia);
        }
        for name in &self.model.def_order {
            let talia = self.names.global(name);
            self.global.insert(name.clone(), talia);
        }
    }

    fn name_records(&mut self) -> R<()> {
        let mut found: Vec<Ty> = Vec::new();
        let types: Vec<Ty> = self
            .inf
            .node
            .values()
            .map(|ty| self.inf.u.resolve(ty))
            .collect();
        let mut extra: Vec<Ty> = self
            .inf
            .vars
            .iter()
            .map(|ty| self.inf.u.resolve(ty))
            .collect();
        extra.extend(types);
        for ty in &extra {
            records::collect_records(ty, &mut found);
        }
        found.sort_by_key(|ty| format!("{ty:?}"));
        found.dedup();
        for ty in found {
            let Ty::Record(fields) = &ty else { continue };
            if !self.inf.u.complete(&ty) {
                continue;
            }
            let base = format!(
                "Rec{}",
                fields
                    .keys()
                    .filter(|field| *field != super::types::SHAPE)
                    .map(|field| super::names::pascal(field))
                    .collect::<Vec<_>>()
                    .join("")
            );
            let name = self.names.type_name(&base);
            self.records.push((ty.clone(), name));
        }
        Ok(())
    }
}
