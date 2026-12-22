use super::ast::{Binder, Def, DefBody, Expr, Kind, PathStep};
use super::cfg::Value;
use super::infer::{DefTy, Enum, IResult, Infer, Pending, binder_names, mentions};
use super::scope::Global;
use super::types::Ty;
use super::{Place, Refusal};

impl<'m> Infer<'m> {
    pub(super) fn const_ty(&mut self, index: usize, value: &Value, at: &Place) -> IResult<Ty> {
        if let Some(ty) = self.consts.get(&index) {
            return Ok(ty.clone());
        }
        let name = self.model.constants[index].0.clone();
        let ty = self.value_ty(&name, value, true, at)?;
        self.consts.insert(index, ty.clone());
        Ok(ty)
    }

    pub(super) fn value_ty(
        &mut self,
        constant: &str,
        value: &Value,
        top: bool,
        at: &Place,
    ) -> IResult<Ty> {
        Ok(match value {
            Value::Int(_) => Ty::Int,
            Value::Bool(_) => Ty::Bool,
            Value::Str(_) => Ty::Str,
            Value::Model(name) if top => {
                let ty = self.u.fresh();
                self.lone.push((constant.into(), name.clone(), ty.clone()));
                ty
            }
            Value::Model(_) => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    "a model value inside a tuple or a nested set",
                ));
            }
            Value::Set(items)
                if !items.is_empty()
                    && items.iter().all(|item| matches!(item, Value::Model(_))) =>
            {
                let members: Vec<String> = items
                    .iter()
                    .map(|item| match item {
                        Value::Model(name) => name.clone(),
                        _ => unreachable!(),
                    })
                    .collect();
                let mut known: Vec<usize> = Vec::new();
                for (index, known_enum) in self.enums.iter().enumerate() {
                    if members
                        .iter()
                        .any(|member| known_enum.members.contains(member))
                    {
                        let root = self.u.enum_root(index);
                        if !known.contains(&root) {
                            known.push(root);
                        }
                    }
                }
                let Some(&target) = known.first() else {
                    self.enums.push(Enum {
                        name: constant.into(),
                        members,
                    });
                    return Ok(Ty::Set(Box::new(Ty::Enum(self.enums.len() - 1))));
                };
                for other in &known[1..] {
                    self.unify(&Ty::Enum(*other), &Ty::Enum(target), at)?;
                }
                let target = self.u.enum_root(target);
                let all: Vec<String> = self
                    .enums
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| self.u.enum_root(*index) == target)
                    .flat_map(|(_, known_enum)| known_enum.members.clone())
                    .collect();
                for member in members {
                    if !all.contains(&member) {
                        self.enums[target].members.push(member);
                    }
                }
                Ty::Set(Box::new(Ty::Enum(target)))
            }
            Value::Set(items) => {
                let element = self.u.fresh();
                for item in items {
                    let ty = self.value_ty(constant, item, false, at)?;
                    self.unify(&element, &ty, at)?;
                }
                Ty::Set(Box::new(element))
            }
            Value::Tuple(items) => {
                let mut types = Vec::new();
                for item in items {
                    types.push(self.value_ty(constant, item, false, at)?);
                }
                Ty::Tuple(types)
            }
        })
    }

    pub fn def_ty(&mut self, def: &'m Def) -> IResult<DefTy> {
        if let Some(known) = self.defs.get(&def.name) {
            return Ok(known.clone());
        }
        if !self.started.insert(def.name.clone()) {
            return match self.in_progress.last() {
                Some((name, ty)) if *name == def.name && !def.params.is_empty() => {
                    self.recursive.insert(def.name.clone());
                    Ok(ty.clone())
                }
                _ => Err(Refusal::unsupported(
                    def.at.clone(),
                    "a recursive definition other than an operator that calls itself (census OP5, OP7 mutual recursion, OP8)",
                )),
            };
        }
        if def.symbol && def.params.len() != 2 {
            return Err(Refusal::unsupported(
                def.at.clone(),
                "a user-defined prefix or postfix operator symbol (census OP11)",
            ));
        }
        let saved = std::mem::take(&mut self.locals);
        let mut params = Vec::new();
        for (name, arity) in &def.params {
            if *arity > 0 {
                self.locals = saved;
                return Err(Refusal::unsupported(
                    def.at.clone(),
                    "an operator argument F(_) (census OP3)",
                ));
            }
            let ty = self.u.fresh();
            self.locals.push((name.clone(), ty.clone(), 0));
            params.push(ty);
        }
        let provisional = DefTy {
            params: params.clone(),
            result: self.u.fresh(),
            level: 0,
        };
        if let Err(refusal) = self.seed_def(&def.name, &params, &provisional.result, &def.at) {
            self.locals = saved;
            return Err(refusal);
        }
        self.in_progress
            .push((def.name.clone(), provisional.clone()));
        let result = match &def.body {
            DefBody::Expr(body) => self.expr(body),
            DefBody::Function(binders, body) => self.function(binders, body, &def.at),
            DefBody::Instance(_) => Err(Refusal::unsupported(
                def.at.clone(),
                "a named INSTANCE (census INST2)",
            )),
        };
        let recursive = self.recursive.contains(&def.name);
        let measure = match self.model.measures.get(&def.name) {
            Some(measure) => self
                .expr(measure)
                .and_then(|(ty, _)| self.unify(&Ty::Int, &ty, &measure.at))
                .map_err(|why| {
                    super::annot::error(
                        &measure.at,
                        format!(
                            "the decreases measure of {} must be an integer: {why}",
                            def.name
                        ),
                    )
                }),
            None => Ok(()),
        };
        self.locals = saved;
        self.in_progress.pop();
        measure?;
        if let Some(measure) = self.model.measures.get(&def.name) {
            super::measure_static::check(self.model, def, measure)?;
        }
        let (result, level) = result?;
        if !recursive && let Some(measure) = self.model.measures.get(&def.name) {
            return Err(super::annot::error(
                &measure.at,
                format!(
                    "a decreases measure on the non-recursive operator {}",
                    def.name
                ),
            ));
        }
        self.unify(&provisional.result, &result, &def.at)?;
        let ty = DefTy {
            params,
            result,
            level,
        };
        self.defs.insert(def.name.clone(), ty.clone());
        Ok(ty)
    }

    pub(super) fn function(
        &mut self,
        binders: &'m [Binder],
        body: &'m Expr,
        at: &Place,
    ) -> IResult<(Ty, u8)> {
        let mut keys = Vec::new();
        let mut level = 0;
        let mut bound = 0;
        for binder in binders {
            let (key, binder_level) = self.bind(binder)?;
            keys.push(key);
            level = level.max(binder_level);
            bound += binder_names(binder);
        }
        let key = if keys.len() == 1 {
            keys.remove(0)
        } else {
            Ty::Tuple(keys)
        };
        let result = self.expr(body);
        self.locals.truncate(self.locals.len() - bound);
        let (value, body_level) = result?;
        let value = self.written_value(body, value, None)?;
        let function = self.u.fresh();
        self.unify(&function, &Ty::Map(Box::new(key), Box::new(value)), at)?;
        Ok((function, level.max(body_level)))
    }

    pub(super) fn let_in(&mut self, defs: &'m [Def], body: &'m Expr) -> IResult<(Ty, u8)> {
        let mut pushed = 0;
        let mut result = Ok(());
        for def in defs {
            if self.check_unused_cast_def(def, defs, body)? {
                continue;
            }
            if !def.params.is_empty() || def.symbol {
                result = Err(Refusal::unsupported(
                    def.at.clone(),
                    "a LET definition with parameters (census OP10)",
                ));
                break;
            }
            let value = match &def.body {
                DefBody::Expr(value) => {
                    if mentions(value, &def.name) {
                        Err(Refusal::unsupported(
                            def.at.clone(),
                            "a recursive LET definition (census OP8)",
                        ))
                    } else {
                        self.expr(value)
                    }
                }
                DefBody::Function(binders, value) if mentions(value, &def.name) => {
                    let own = self.u.fresh();
                    self.locals.push((def.name.clone(), own.clone(), 1));
                    let result = self.function(binders, value, &def.at);
                    self.locals.pop();
                    result.and_then(|(ty, level)| {
                        self.unify(&own, &ty, &def.at)?;
                        Ok((ty, level))
                    })
                }
                DefBody::Function(binders, value) => self.function(binders, value, &def.at),
                DefBody::Instance(_) => {
                    Err(Refusal::unsupported(def.at.clone(), "LET with INSTANCE"))
                }
            };
            let value = value.and_then(|(ty, level)| {
                self.seed_let(&def.name, &def.at, &ty)?;
                Ok((ty, level))
            });
            match value {
                Ok((ty, level)) => {
                    self.locals.push((def.name.clone(), ty, level));
                    pushed += 1;
                }
                Err(error) => {
                    result = Err(error);
                    break;
                }
            }
        }
        let value = result.and_then(|()| self.expr(body));
        self.locals.truncate(self.locals.len() - pushed);
        value
    }

    pub(super) fn name(&mut self, name: &str, args: &'m [Expr], at: &Place) -> IResult<(Ty, u8)> {
        if let Some((_, ty, level)) = self.locals.iter().rev().find(|(local, _, _)| local == name) {
            if !args.is_empty() {
                return Err(Refusal::unsupported(
                    at.clone(),
                    "a call of an operator parameter (census OP3)",
                ));
            }
            return Ok((ty.clone(), *level));
        }
        if name == "\\X" {
            let mut items = Vec::new();
            let mut level = 0;
            for arg in args {
                let (set, arg_level) = self.expr(arg)?;
                let element = self.u.fresh();
                self.unify(&set, &Ty::Set(Box::new(element.clone())), &arg.at)?;
                items.push(element);
                level = level.max(arg_level);
            }
            return Ok((Ty::Set(Box::new(Ty::Tuple(items))), level));
        }
        match self.model.global(name, at)? {
            Global::Def(def) => {
                if args.is_empty() && !def.params.is_empty() {
                    return Err(Refusal::unsupported(
                        at.clone(),
                        "an operator passed as an argument (census OP3)",
                    ));
                }
                if def.params.len() != args.len() {
                    return Err(Refusal::syntax(
                        at.clone(),
                        &format!("{name} takes {} arguments", def.params.len()),
                    ));
                }
                let def_ty = self.def_ty(def)?;
                let own_call = self
                    .in_progress
                    .last()
                    .is_some_and(|(own, _)| *own == def.name);
                if own_call
                    && !super::recursion::shrinks(def, args)
                    && !self.model.measures.contains_key(&def.name)
                {
                    let Some(param) = super::recursion::proven_measure(def) else {
                        return Err(Refusal::unsupported(
                            at.clone(),
                            "a recursive call that does not visibly shrink a parameter (Talia needs p - k, Tail(p) or p \\ {CHOOSE x \\in p : ...}; census OP5); give the measure in a comment \\* @talia: decreases m above the definition",
                        ));
                    };
                    self.measures.insert(def.name.clone(), param);
                }
                let mut level = def_ty.level;
                for (arg, param) in args.iter().zip(&def_ty.params) {
                    let (ty, arg_level) = self.expr(arg)?;
                    self.unify(param, &ty, &arg.at)?;
                    level = level.max(arg_level);
                }
                Ok((def_ty.result, level))
            }
            Global::Const(index, value) => {
                if !args.is_empty() {
                    return Err(Refusal::syntax(
                        at.clone(),
                        &format!("{name} takes no arguments"),
                    ));
                }
                Ok((self.const_ty(index, value, at)?, 0))
            }
            Global::Var(index) => Ok((self.vars[index].clone(), 1)),
            Global::Builtin(builtin) => self.builtin(builtin, args, at),
        }
    }

    pub(super) fn except(
        &mut self,
        f: &'m Expr,
        updates: &'m [(Vec<PathStep>, Expr)],
        at: &Place,
    ) -> IResult<(Ty, u8)> {
        let (f_ty, mut level) = self.expr(f)?;
        for (path, value) in updates {
            let mut current = f_ty.clone();
            for step in path {
                let next = self.u.fresh();
                match step {
                    PathStep::Index(args) => {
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
                        self.pending.push(Pending::Apply {
                            f: current,
                            args: arg_tys,
                            literal,
                            result: next.clone(),
                            at: at.clone(),
                            key: (args.len() == 1).then(|| (&args[0] as *const Expr, true)),
                        });
                    }
                    PathStep::Field(field) => {
                        self.pending.push(Pending::Field {
                            record: current,
                            field: field.clone(),
                            result: next.clone(),
                            at: at.clone(),
                        });
                    }
                }
                current = next;
            }
            self.locals.push(("@".into(), current.clone(), level));
            let result = self.expr(value);
            self.locals.pop();
            let (value_ty, value_level) = result?;
            let value_ty = self.written_value(value, value_ty, Some(&current))?;
            self.unify(&current, &value_ty, &value.at)?;
            level = level.max(value_level);
        }
        Ok((f_ty, level))
    }

    pub(super) fn select_seq(&mut self, args: &'m [Expr], at: &Place) -> IResult<(Ty, u8)> {
        let [list, test] = args else {
            return Err(Refusal::syntax(at.clone(), "SelectSeq takes 2 arguments"));
        };
        if let Some(cast) = test.casts.first() {
            return Err(super::annot::error(
                &cast.at,
                "a cast on an operator argument of SelectSeq cannot describe a value; cast the predicate result instead",
            ));
        }
        let Kind::Lambda(names, body) = &test.kind else {
            return Err(Refusal::unsupported(
                test.at.clone(),
                "SelectSeq with an operator argument of this shape (census OP3)",
            ));
        };
        let [name] = names.as_slice() else {
            return Err(Refusal::syntax(
                test.at.clone(),
                "the test of SelectSeq takes 1 argument",
            ));
        };
        let (ty, level) = self.expr(list)?;
        let element = self.u.fresh();
        self.unify(&ty, &Ty::Seq(Box::new(element.clone())), &list.at)?;
        self.locals.push((name.clone(), element.clone(), 0));
        let result = self.expr(body);
        self.locals.pop();
        let (body_ty, body_level) = result?;
        self.unify(&body_ty, &Ty::Bool, &body.at)?;
        Ok((Ty::Seq(Box::new(element)), level.max(body_level)))
    }
}
