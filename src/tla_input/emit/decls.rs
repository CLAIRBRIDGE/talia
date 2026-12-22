use super::super::ast::{DefBody, Expr, Kind};
use super::super::cfg::Value;
use super::super::scope::Global;
use super::super::types::Ty;
use super::super::{Import, Place, Refusal};
use super::action::Ctx;
use super::expr::Mode;
use super::props::Parts;
use super::stmt::{Path, Stmt, print};
use super::{Bind, Emitter, Env, R, bind};
use std::collections::{BTreeMap, BTreeSet};

mod fair_guard;
mod symmetry;

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    pub(super) fn translate(&mut self, parts: &Parts<'m>) -> R<()> {
        let variables = self.model.variables.len();
        if let Kind::Name(name, args) = &parts.next.kind
            && args.is_empty()
        {
            self.step_def = Some(name.clone());
        }
        let init = self.steps(
            &[(parts.init, None)],
            &Path::new(variables),
            &Ctx {
                init: true,
                origin: parts.init.at.clone(),
            },
        );
        self.out.init = match init {
            Ok(init) => {
                let mut text = String::from("init {\n");
                print(&init, 1, &mut text);
                text.push('}');
                text
            }
            Err(refusal) if refusal.to_string().contains("census ACT2") => {
                self.init_as_set(parts.init)?
            }
            Err(refusal) => return Err(refusal),
        };
        self.step_formula = Some(parts.next);
        let step = self.steps(
            &[(parts.next, None)],
            &Path::new(variables),
            &Ctx {
                init: false,
                origin: parts.next.at.clone(),
            },
        )?;
        self.actions()?;
        self.guarded_fairness(parts)?;
        let groups = self.fairness(parts)?;
        let groups = self.replace_in_next(groups);
        let step = if groups.is_empty() {
            step
        } else {
            let mut branches = vec![step];
            branches.extend(groups.into_iter().map(|group| vec![group]));
            vec![super::action::choose(branches)]
        };
        let mut text = String::from("step {\n");
        print(&step, 1, &mut text);
        text.push('}');
        self.out.step = text;
        self.properties()?;
        self.spec_clauses()?;
        self.assumes()?;
        self.definitions()?;
        self.actions()?;
        self.definitions()?;
        let properties = std::mem::take(&mut self.out.properties);
        for (index, (name, keyword, body)) in properties.iter().enumerate() {
            let parts = properties
                .iter()
                .filter(|(other, ..)| other == name)
                .count();
            let part = properties[..index]
                .iter()
                .filter(|(other, ..)| other == name)
                .count();
            let talia = if parts == 1 {
                self.property_name(name)
            } else {
                self.names.global(&format!("{name}_part{}", part + 1))
            };
            let name = name.clone();
            self.out
                .property_text
                .push(format!("{keyword} {talia} {{\n  {body}\n}}"));
            self.out.property_names.push((name, talia));
        }
        for (index, (name, _)) in self.model.variables.iter().enumerate() {
            let ty = self.inf.vars[index].clone();
            let ty = self.ty_text(&ty, &self.model.variables[index].1)?;
            self.out
                .states
                .push(format!("state {}: {ty}", self.global[name]));
        }
        Ok(())
    }

    fn actions(&mut self) -> R<()> {
        loop {
            let Some(name) = self
                .invoked
                .keys()
                .chain(self.enabled_actions.iter())
                .find(|name| !self.written.contains(&format!("action {name}")))
                .cloned()
            else {
                return Ok(());
            };
            self.written.insert(format!("action {name}"));
            let model = self.model;
            let def = &model.defs[&name];
            let DefBody::Expr(body) = &def.body else {
                return refuse(&def.at, "an action defined as a function");
            };
            let types = self.inf.defs[&name].params.clone();
            let mut env: Env<'m> = None;
            let mut params = Vec::new();
            let saved = self.scope.len();
            for (index, ((param, _), ty)) in def.params.iter().zip(&types).enumerate() {
                let talia = self.names.value(param, &self.scope);
                self.scope.push(talia.clone());
                let sets = self.param_sets(&def.name, index);
                env = bind(&env, param, Bind::Name(talia.clone(), sets));
                self.bound_types.insert(talia.clone(), ty.clone());
                params.push(format!("{talia}: {}", self.ty_text(ty, &def.at)?));
            }
            let ctx = Ctx {
                init: false,
                origin: def.at.clone(),
            };
            let body = self.steps(&[(body, env)], &Path::new(self.model.variables.len()), &ctx);
            self.scope.truncate(saved);
            let body = body?;
            let header = if params.is_empty() {
                format!("action {}", self.global[&name])
            } else {
                format!("action {}({})", self.global[&name], params.join(", "))
            };
            let mut text = String::new();
            print(&[Stmt::Block(header, body)], 0, &mut text);
            let order = self
                .model
                .def_order
                .iter()
                .position(|known| known == &name)
                .unwrap_or(0);
            self.out.actions.insert(order, text);
        }
    }

    pub(super) fn definitions(&mut self) -> R<()> {
        loop {
            let pending: Vec<String> = self
                .needed
                .iter()
                .chain(self.force_derived.iter())
                .filter(|name| !self.written.contains(&format!("def {name}")))
                .cloned()
                .collect();
            let Some(name) = pending.into_iter().next() else {
                return Ok(());
            };
            self.written.insert(format!("def {name}"));
            let model = self.model;
            let def = &model.defs[&name];
            let ty =
                self.inf.defs.get(&name).cloned().ok_or_else(|| {
                    Refusal::internal(def.at.clone(), &format!("no type for {name}"))
                })?;
            let talia = self.global[&name].clone();
            let saved = self.scope.len();
            let mut env: Env<'m> = None;
            let mut params = Vec::new();
            for (index, ((param, _), param_ty)) in def.params.iter().zip(&ty.params).enumerate() {
                let bound = self.names.value(param, &self.scope);
                self.scope.push(bound.clone());
                let sets = self.param_sets(&def.name, index);
                env = bind(&env, param, Bind::Name(bound.clone(), sets));
                self.bound_types.insert(bound.clone(), param_ty.clone());
                params.push(format!("{bound}: {}", self.ty_text(param_ty, &def.at)?));
            }
            self.uses = Some(BTreeSet::new());
            let measure = self.measure(def, &env)?;
            let value = match &def.body {
                DefBody::Expr(body) => self.ex(body, &env, Mode::Plain),
                DefBody::Function(..) => match self.model.global(&name, &def.at)? {
                    Global::Def(def) => self.function_value(def, &env, Mode::Plain),
                    _ => unreachable!("a definition"),
                },
                DefBody::Instance(_) => refuse(&def.at, "a named INSTANCE (census INST2)"),
            };
            self.scope.truncate(saved);
            let uses = self.uses.take().unwrap_or_default();
            let value = value?.0;
            let result = self.ty_text(&ty.result, &def.at)?;
            let text = if !def.params.is_empty() {
                format!(
                    "fn {talia}({}) -> {result}{measure} {{\n  {value}\n}}",
                    params.join(", ")
                )
            } else if ty.level == 0 && !self.force_derived.contains(&name) {
                format!("const {talia}: {result} = {value}")
            } else {
                format!("derived {talia} = {value}")
            };
            let order = self
                .model
                .def_order
                .iter()
                .position(|known| known == &name)
                .unwrap_or(0);
            self.out.defs.insert(order, text);
            self.out.def_uses.insert(order, (name.clone(), uses));
        }
    }

    fn ordered_defs(&self) -> Vec<&String> {
        fn visit<'a>(
            order: usize,
            emitter: &'a Emitter<'_>,
            by_name: &BTreeMap<&str, usize>,
            done: &mut BTreeSet<usize>,
            out: &mut Vec<&'a String>,
        ) {
            if !done.insert(order) {
                return;
            }
            if let Some((_, uses)) = emitter.out.def_uses.get(&order) {
                for used in uses {
                    if let Some(next) = by_name.get(used.as_str()) {
                        visit(*next, emitter, by_name, done, out);
                    }
                }
            }
            out.push(&emitter.out.defs[&order]);
        }
        let by_name: BTreeMap<&str, usize> = self
            .out
            .def_uses
            .iter()
            .map(|(order, (name, _))| (name.as_str(), *order))
            .collect();
        let mut done = BTreeSet::new();
        let mut out = Vec::new();
        for order in self.out.defs.keys() {
            visit(*order, self, &by_name, &mut done, &mut out);
        }
        out
    }

    fn spec_clauses(&mut self) -> R<()> {
        let cfg = self.model.cfg.clone();
        for (name, at) in &cfg.constraints {
            let talia = self.derived_target(name, at)?;
            self.out.spec.push(format!("constraint {talia}"));
        }
        for (name, at) in &cfg.action_constraints {
            let body = self.def_body(name, at)?;
            let text = self.ex(body, &None, Mode::Prop)?;
            self.out.spec.push(format!("action constraint {}", text.0));
        }
        if let Some((name, at)) = &cfg.view {
            let talia = self.derived_target(name, at)?;
            self.out.spec.push(format!("view {talia}"));
        }
        if let Some((name, at)) = &cfg.symmetry {
            self.symmetry_clause(name, at)?;
        }
        if !cfg.check_deadlock {
            self.out.spec.push("allow Deadlock".into());
        }
        Ok(())
    }

    fn def_body(&self, name: &str, at: &Place) -> R<&'m Expr> {
        match self.model.global(name, at)? {
            Global::Def(def) if def.params.is_empty() => match &def.body {
                DefBody::Expr(body) => Ok(body),
                _ => refuse(at, "this definition in the cfg"),
            },
            _ => Err(Refusal::syntax(
                at.clone(),
                &format!("{name} is not a definition without parameters"),
            )),
        }
    }

    fn derived_target(&mut self, name: &str, at: &Place) -> R<String> {
        let body = self.def_body(name, at)?;
        if self.level_of(body) >= 2 {
            return refuse(at, "a CONSTRAINT or VIEW that reads x'");
        }
        let def = self
            .model
            .def_named(name)
            .expect("def_body found a definition");
        self.force_derived.insert(def.name.clone());
        Ok(self.global[&def.name].clone())
    }

    pub(super) fn assumes(&mut self) -> R<()> {
        self.computed_at_start()?;
        for (name, assumption) in &self.model.assumes {
            if self.level_of(assumption) > 0 {
                return refuse(&assumption.at, "an ASSUME that reads state");
            }
            let text = self.ex(assumption, &None, Mode::Plain)?;
            let talia = match name {
                Some(name) => self.names.global(name),
                None => self
                    .names
                    .global(&format!("assumption_{}", assumption.at.line)),
            };
            self.out
                .assumes
                .push(format!("assume {talia} {{\n  {}\n}}", text.0));
            let tla = name.clone().unwrap_or_else(|| "ASSUME".into());
            self.out
                .assume_names
                .push((talia, tla, assumption.at.clone()));
        }
        Ok(())
    }

    pub(super) fn assemble(&mut self) -> R<Import> {
        let model = self.model;
        let mut text = format!(
            "# Generated by talia import from {}.tla and {}.cfg.\n\n",
            model.module, model.cfg_stem
        );
        text.push_str(&self.enum_and_sum_types()?);
        for (ty, name) in &self.records {
            let Ty::Record(fields) = ty else { continue };
            let mut parts = Vec::new();
            for (field, field_ty) in fields {
                parts.push(format!(
                    "{}: {}",
                    super::super::names::snake(field),
                    self.ty_text(field_ty, &model.root_place)?
                ));
            }
            text.push_str(&format!(
                "type {name} {{\n  {name}({})\n}}\n\n",
                parts.join(", ")
            ));
        }
        let mut scenario = Vec::new();
        for index in self.used_consts.clone() {
            let (name, _, at) = &model.constants[index];
            let Ok(Global::Const(_, value)) = model.global(name, at) else {
                continue;
            };
            let ty = self
                .inf
                .consts
                .get(&index)
                .cloned()
                .unwrap_or(Ty::Var(usize::MAX));
            let ty_text = self.ty_text(&ty, at)?;
            let value_text = self.value_text(value, &self.inf.u.resolve(&ty), at)?;
            if matches!(value, Value::Model(_)) {
                text.push_str(&format!(
                    "const {}: {ty_text} = {value_text}\n",
                    self.global[name]
                ));
            } else {
                text.push_str(&format!("param {}: {ty_text}\n", self.global[name]));
                scenario.push(format!("  {} = {value_text}", self.global[name]));
            }
        }
        text.push('\n');
        if let Some(name) = &self.function_set {
            text = text.replacen("\n\n", "\n\nuse talia:functions\n\n", 1);
            text.push_str(&format!(
                "fn {name}(keys: Set(k), values: Set(v)) -> Set(Map(k, v)) {{\n  functions.fold_set(keys, fn(maps, key) {{\n    {{map.insert(m, key, value) for m in maps, value in values}}\n  }}, set.of({{:}}))\n}}\n\n"
            ));
        }
        for definition in self.ordered_defs() {
            text.push_str(definition);
            text.push_str("\n\n");
        }
        for state in &self.out.states {
            text.push_str(state);
            text.push('\n');
        }
        text.push('\n');
        text.push_str(&self.out.init);
        text.push_str("\n\n");
        for action in self.out.actions.values() {
            text.push_str(action);
            text.push('\n');
        }
        text.push_str(&self.out.step);
        text.push_str("\n\n");
        for property in self.out.property_text.iter().chain(&self.out.assumes) {
            text.push_str(property);
            text.push_str("\n\n");
        }
        let mut spec = self.out.spec.clone();
        if !scenario.is_empty() {
            let name = self.names.global(&model.cfg_stem);
            text.push_str(&format!(
                "scenario {name} {{\n{}\n}}\n\n",
                scenario.join("\n")
            ));
            spec.push(format!("run {name}"));
        }
        text.push_str("spec main {\n");
        for clause in &spec {
            text.push_str(&format!("  {clause}\n"));
        }
        text.push_str("}\n");
        let formatted = crate::format::format_source(&text).map_err(|error| {
            Refusal::internal(
                model.root_place.clone(),
                &format!("the formatter refused the text: {error}\n{text}"),
            )
        })?;
        Ok(Import {
            file_name: format!("{}.tal", model.module),
            text: formatted,
            properties: self.out.property_names.clone(),
            deadlock: model.cfg.check_deadlock,
            origins: Vec::new(),
            notes: self.out.notes.clone(),
            members: self.out.members.clone(),
            fillers: self.out.fillers.borrow().clone(),
            warnings: self.out.warnings.clone(),
            constant: false,
            pinned_judge: false,
            tlc_one_worker: false,
            trace_map: self.trace_map(),
        })
    }
}
