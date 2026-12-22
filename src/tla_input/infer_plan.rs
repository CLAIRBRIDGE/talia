use super::ast::{Binder, Expr};
use super::infer::{IResult, Infer};
use super::infer_opt::Coerce;
use super::infer_sum::SumTy;
use super::scope::Global;
use super::sumty::{Conv, Mapping, Member, Payload, Plan, STy};
use super::types::Ty;
use super::{Place, Refusal};
use std::collections::BTreeMap;
use std::rc::Rc;

thread_local! {
    pub static COVERAGE: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

fn disagree(at: &Place, derived: &Ty, solved: &Ty) -> Refusal {
    Refusal::internal(
        at.clone(),
        &format!(
            "the two typings of this model disagree: inference derives {derived:?} and the solver of declared sums gives {solved:?}"
        ),
    )
}

impl<'m> Infer<'m> {
    pub fn install_plan(&mut self, plan: Plan) -> IResult<()> {
        let plan = Rc::new(plan);
        self.plan = Some(plan.clone());
        for index in 0..plan.tables.sums.len() {
            let sum = self.plan_sum(&plan, index)?;
            self.sums.push(sum);
        }
        if let Some(none) = plan.tables.none {
            self.nones.insert(plan.tables.atoms[none].name.clone());
        }
        let root = self.model.root_place.clone();
        for (a, b) in &plan.aliases {
            let (a, b) = (self.member_ty(&plan, *a)?, self.member_ty(&plan, *b)?);
            self.agree(&a, &b, &root)?;
        }
        for (index, solved) in plan.vars.iter().enumerate() {
            let solved = self.sty(solved)?;
            let var = self.vars[index].clone();
            self.agree(&var, &solved, &root)?;
        }
        Ok(())
    }

    fn plan_sum(&mut self, plan: &Plan, index: usize) -> IResult<SumTy> {
        let decl = &plan.tables.sums[index];
        let not_built = |what: &str| {
            Err(Refusal::unsupported(
                decl.at.clone(),
                &format!(
                    "the type declaration {}: {what} (not supported yet for a model that declares a sum)",
                    decl.name
                ),
            ))
        };
        let mut ctors = Vec::new();
        let mut tags = Vec::new();
        for ctor in &decl.ctors {
            let payload = match (&decl.mapping, &ctor.payload) {
                (Mapping::Kind, Payload::One(ty)) => self.sty(ty)?,
                (Mapping::Tag(_), Payload::Fields(fields)) => {
                    let mut record = BTreeMap::new();
                    for (field, ty) in fields {
                        record.insert(field.clone(), self.sty(ty)?);
                    }
                    Ty::Record(record)
                }
                (Mapping::Kind, Payload::Nil(_)) => Ty::Record(BTreeMap::new()),
                (_, Payload::Nil(_)) => return not_built("a fieldless constructor `C as X`"),
                _ => return not_built("a sum by position"),
            };
            ctors.push((ctor.name.clone(), payload));
            tags.push(ctor.tag.clone().unwrap_or_else(|| ctor.name.clone()));
        }
        let tag = match &decl.mapping {
            Mapping::Tag(field) => Some((field.clone().unwrap_or_default(), tags)),
            _ => None,
        };
        Ok(SumTy {
            name: decl.name.clone(),
            ctors,
            tag,
            tr2: None,
        })
    }

    fn member_ty(&mut self, plan: &Plan, member: Member) -> IResult<Ty> {
        match member {
            Member::Enum(e) => self.sty(&STy::Enum(e)),
            Member::Lone(l) => self.constant_ty(&plan.tables.lones[l].0),
        }
    }

    fn constant_ty(&mut self, name: &str) -> IResult<Ty> {
        let at = self.model.root_place.clone();
        match self.model.global(name, &at)? {
            Global::Const(index, value) => self.const_ty(index, value, &at),
            _ => Err(Refusal::internal(
                at,
                &format!("the solver's plan names {name}, which is not a CONSTANT"),
            )),
        }
    }

    fn enum_set_ty(&mut self, index: usize) -> IResult<Ty> {
        let plan = self.plan.clone().expect("a model on the solver path");
        let (name, members) = &plan.tables.enums[index];
        let at = self.model.root_place.clone();
        if let Global::Def(_) = self.model.global(name, &at)? {
            let mut element: Option<Ty> = None;
            for member in members {
                let ty = self.constant_ty(member)?;
                match &element {
                    Some(known) => self.agree(&ty, known, &at)?,
                    None => element = Some(ty),
                }
            }
            return Ok(Ty::Set(Box::new(element.unwrap_or_else(|| self.u.fresh()))));
        }
        self.constant_ty(name)
    }

    pub(super) fn sty(&mut self, ty: &STy) -> IResult<Ty> {
        let plan = self.plan.clone().expect("a model on the solver path");
        Ok(match ty {
            STy::Unknown => self.u.fresh(),
            STy::Int => Ty::Int,
            STy::Bool => Ty::Bool,
            STy::Str => Ty::Str,
            STy::Enum(e) => match self.enum_set_ty(*e)? {
                Ty::Set(element) => self.u.head(&element),
                other => {
                    return Err(disagree(
                        &self.model.root_place.clone(),
                        &other,
                        &Ty::Set(Box::new(Ty::Int)),
                    ));
                }
            },
            STy::Lone(l) => self.constant_ty(&plan.tables.lones[*l].0)?,
            STy::Atom(a) => match self.constant_ty(&plan.tables.atoms[*a].name) {
                Ok(ty) => ty,
                Err(_) => self.u.fresh(),
            },
            STy::Set(inner) => Ty::Set(Box::new(self.sty(inner)?)),
            STy::Seq(inner) => Ty::Seq(Box::new(self.sty(inner)?)),
            STy::Map(key, value) => Ty::Map(Box::new(self.sty(key)?), Box::new(self.sty(value)?)),
            STy::Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|item| self.sty(item))
                    .collect::<IResult<_>>()?,
            ),
            STy::Record(fields) => Ty::Record(
                fields
                    .iter()
                    .map(|(name, field)| Ok((name.clone(), self.sty(field)?)))
                    .collect::<IResult<_>>()?,
            ),
            STy::Sum(s) => Ty::Sum(*s),
            STy::Opt(payload, _) => Ty::Opt(Box::new(self.sty(payload)?)),
        })
    }

    pub(super) fn agree(&mut self, derived: &Ty, solved: &Ty, at: &Place) -> IResult<()> {
        let (before_derived, before_solved) = (self.u.resolve(derived), self.u.resolve(solved));
        self.u
            .unify(derived, solved)
            .map_err(|_| disagree(at, &before_derived, &before_solved))
    }

    pub(super) fn seed_name(&mut self, ty: &Ty, solved: Option<&STy>, at: &Place) -> IResult<()> {
        if let Some(solved) = solved {
            let solved = self.sty(solved)?;
            self.agree(ty, &solved, at)?;
        }
        Ok(())
    }

    pub(super) fn seed_binder(&mut self, binder: &Binder, element: &Ty) -> IResult<()> {
        let Some(plan) = self.plan.clone() else {
            return Ok(());
        };
        let solved = plan.binders.get(&(binder as *const Binder as usize));
        self.seed_name(element, solved, &binder.at)
    }

    pub(super) fn seed_def(
        &mut self,
        name: &str,
        params: &[Ty],
        result: &Ty,
        at: &Place,
    ) -> IResult<()> {
        let Some(plan) = self.plan.clone() else {
            return Ok(());
        };
        let Some((solved_params, solved_result)) = plan.defs.get(name) else {
            return Ok(());
        };
        for (param, solved) in params.iter().zip(solved_params) {
            self.seed_name(param, Some(solved), at)?;
        }
        self.seed_name(result, Some(solved_result), at)
    }

    pub(super) fn seed_let(&mut self, name: &str, at: &Place, ty: &Ty) -> IResult<()> {
        let Some(plan) = self.plan.clone() else {
            return Ok(());
        };
        let solved = plan
            .lets
            .iter()
            .find(|(known, place, _)| known == name && place == at)
            .map(|(_, _, ty)| ty.clone());
        self.seed_name(ty, solved.as_ref(), at)
    }

    pub(super) fn plan_node(&mut self, e: &'m Expr, derived: Ty) -> IResult<Ty> {
        let plan = self.plan.clone().expect("a model on the solver path");
        let node = e as *const Expr;
        let typed = plan.node_ty.get(&(node as usize));
        COVERAGE.with(|count| {
            let (visited, untyped) = count.get();
            count.set((visited + 1, untyped + usize::from(typed.is_none())));
        });
        let Some(found) = typed else {
            return Err(Refusal::internal(
                e.at.clone(),
                &format!(
                    "a node that the solver of declared sums did not type: {}",
                    super::sumty::node_key(e)
                ),
            ));
        };
        let conv = plan.convs.get(&(node as usize));
        let read = plan.reads.get(&(node as usize));
        if conv.is_some() && read.is_some() {
            return Err(Refusal::internal(
                e.at.clone(),
                "a node with a conversion and a checked read",
            ));
        }
        if let Some((Conv::InPlace, expected)) = conv {
            let expected = self.sty(expected)?;
            self.agree(&derived, &expected, &e.at)?;
            return Ok(derived);
        }
        let found = self.sty(found)?;
        self.agree(&derived, &found, &e.at)?;
        if let Some((_, expected)) = conv {
            let expected = self.sty(expected)?;
            self.plan_expected.insert(node, expected.clone());
            self.coerce.insert(node, Coerce::Plan);
            return Ok(expected);
        }
        if let Some((read, read_ty, _)) = read {
            let solved_read = read_ty.clone();
            let read_ty = self.sty(read_ty)?;
            self.plan_read.insert(node, read_ty.clone());
            if let Some(Conv::Field {
                sum,
                field: name,
                missing,
            }) = innermost(read)
            {
                let read_field = match &solved_read {
                    STy::Record(fields) => fields.get(name).cloned(),
                    _ => None,
                };
                let decl = &plan.tables.sums[*sum];
                let same = (0..decl.ctors.len()).all(|ctor| match decl.value_ty(ctor) {
                    STy::Record(fields) => fields
                        .get(name)
                        .is_none_or(|ty| Some(ty) == read_field.as_ref()),
                    _ => true,
                });
                if !same {
                    return Err(Refusal::unsupported(
                        e.at.clone(),
                        &format!(
                            "the field {name} of the declared type {}, which its constructors give different types (not supported yet for a model that declares a sum)",
                            decl.name
                        ),
                    ));
                }
                if let Some(field) = plan.field_of.get(&(node as usize)) {
                    self.coerce
                        .insert(*field as *const Expr, Coerce::TagField(*sum, *missing));
                }
            }
            if !matches!(read, Conv::Field { .. }) {
                self.coerce.insert(node, Coerce::Plan);
            }
            return Ok(read_ty);
        }
        Ok(found)
    }
}

pub fn innermost(conv: &Conv) -> Option<&Conv> {
    match conv {
        Conv::Narrow { inner, .. } | Conv::Unwrap(inner) if !matches!(**inner, Conv::Same) => {
            innermost(inner)
        }
        Conv::Same => None,
        other => Some(other),
    }
}
