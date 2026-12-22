use super::Refusal;
use super::annot::{Annotation, Payload, TypeDecl};
use super::ast::Expr;
use super::infer::{IResult, Infer};
use super::infer_opt::Coerce;
use super::types::Ty;
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub struct SumTy {
    pub name: String,
    pub ctors: Vec<(String, Ty)>,
    pub tag: Option<(String, Vec<String>)>,
    pub tr2: Option<(String, super::Place)>,
}

impl<'m> Infer<'m> {
    pub fn pre_sums(&mut self) -> IResult<()> {
        let model: &'m super::load::Model = self.model;
        for item in &model.declared {
            if let Annotation::TypeDecl(decl) = &item.annotation {
                self.sum_decl(decl)?;
            }
        }
        Ok(())
    }

    fn sum_decl(&mut self, decl: &TypeDecl) -> IResult<()> {
        let refuse = |what: &str| {
            Err(Refusal::unsupported(
                decl.at.clone(),
                &format!(
                    "the type declaration {}: {what}; the value mapping is built for a sum by kind whose payloads are the integers or the model values of a cfg set",
                    decl.name
                ),
            ))
        };
        if !decl.params.is_empty() {
            return refuse("a type with type parameters");
        }
        let by_tag = match &decl.mapping {
            Some(super::annot::Mapping::Tag(field)) => Some(field.clone()),
            Some(super::annot::Mapping::Fields) => Some(String::new()),
            None if decl
                .ctors
                .iter()
                .all(|ctor| matches!(ctor.payload, Payload::Fields(_))) =>
            {
                Some("type".to_string())
            }
            _ => None,
        };
        if let Some(field) = by_tag {
            let sum = self.tag_decl(decl, &field)?;
            self.sums.push(sum);
            return Ok(());
        }
        if decl
            .mapping
            .as_ref()
            .is_some_and(|mapping| *mapping != super::annot::Mapping::Kind)
        {
            return refuse("a mapping other than by kind");
        }
        let index = self.sums.len();
        let mut ctors = Vec::new();
        for ctor in &decl.ctors {
            let Payload::One(payload) = &ctor.payload else {
                return refuse(&format!(
                    "the constructor {} has no single payload",
                    ctor.name
                ));
            };
            if ctor.value.is_some() {
                return refuse(&format!("the constructor {} has an `as` value", ctor.name));
            }
            let ty = self.declared_ty(payload, &BTreeMap::new())?;
            let ty = match self.u.head(&ty) {
                Ty::Int => Ty::Int,
                Ty::Enum(enum_index) if self.untyped_members(enum_index) => Ty::Enum(enum_index),
                _ => {
                    return refuse(&format!(
                        "the payload of {} is not the integers or the untyped model values of a cfg set",
                        ctor.name
                    ));
                }
            };
            ctors.push((ctor.name.clone(), ty));
        }
        self.sums.push(SumTy {
            name: decl.name.clone(),
            ctors,
            tag: None,
            tr2: None,
        });
        debug_assert_eq!(self.sums.len(), index + 1);
        Ok(())
    }

    fn untyped_members(&self, index: usize) -> bool {
        let root = self.u.enum_root(index);
        self.enums[root]
            .members
            .iter()
            .all(|member| !super::cfg::typed_model_value(member))
    }

    pub fn sum_named(&self, name: &str) -> Option<usize> {
        self.sums.iter().position(|sum| sum.name == name)
    }

    fn ctor_of(&self, sum: usize, ty: &Ty) -> Option<usize> {
        let head = self.u.head(ty);
        self.sums[sum]
            .ctors
            .iter()
            .position(|(_, payload)| match (self.u.head(payload), &head) {
                (Ty::Int, Ty::Int) | (Ty::Str, Ty::Str) => true,
                (Ty::Enum(a), Ty::Enum(b)) => self.u.enum_root(a) == self.u.enum_root(*b),
                _ => false,
            })
    }

    pub fn coerce_sum_eq(
        &mut self,
        a: &'m Expr,
        a_ty: &Ty,
        b: &'m Expr,
        b_ty: &Ty,
    ) -> IResult<bool> {
        if self.plan.is_some() {
            return Ok(false);
        }
        for (sum_ty, value, value_ty) in [(a_ty, b, b_ty), (b_ty, a, a_ty)] {
            if self.coerce_sum_value(sum_ty, value, value_ty)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn coerce_sum_value(
        &mut self,
        target: &Ty,
        value: &'m Expr,
        actual: &Ty,
    ) -> IResult<bool> {
        if self.plan.is_some() {
            return Ok(false);
        }
        let Ty::Sum(sum) = self.u.head(target) else {
            return Ok(false);
        };
        if self.sums[sum].tag.is_some() {
            return self.coerce_tag_eq(sum, value);
        }
        if let Some(ctor) = self.ctor_of(sum, actual) {
            self.coerce
                .insert(value as *const Expr, Coerce::Ctor(sum, ctor));
            return Ok(true);
        }
        Ok(false)
    }

    pub fn coerce_sum_in(&mut self, a_ty: &Ty, set: &'m Expr, set_ty: &Ty) -> bool {
        if self.plan.is_some() {
            return false;
        }
        let (Ty::Sum(sum), Ty::Set(element)) = (self.u.head(a_ty), self.u.head(set_ty)) else {
            return false;
        };
        match self.ctor_of(sum, &element) {
            Some(ctor) => {
                self.coerce
                    .insert(set as *const Expr, Coerce::CtorSet(sum, ctor));
                true
            }
            None => false,
        }
    }

    pub fn read_sum_as_int(&mut self, e: &'m Expr, ty: &Ty) -> Option<Ty> {
        if self.plan.is_some() {
            return None;
        }
        let Ty::Sum(sum) = self.u.head(ty) else {
            return None;
        };
        if self.sums[sum].tag.is_some() {
            return None;
        }
        let ctor = self.ctor_of(sum, &Ty::Int)?;
        self.coerce
            .insert(e as *const Expr, Coerce::SumRead(sum, ctor));
        Some(Ty::Int)
    }

    pub fn tr2_union(
        &mut self,
        a: &'m Expr,
        b: &'m Expr,
        at: &super::Place,
    ) -> IResult<Option<(Ty, u8)>> {
        if self.plan.is_some() {
            return Ok(None);
        }
        let model: &'m super::load::Model = self.model;
        let Some(site) = model.tr2.iter().find(|site| site.at == *at) else {
            return Ok(None);
        };
        let (mut parts, mut inner) = (Vec::new(), Vec::new());
        for side in [a, b] {
            chain(side, &mut parts, &mut inner);
        }
        let mut level = 0;
        let mut elements = Vec::new();
        for part in &parts {
            let (ty, part_level) = self.expr(part)?;
            level = level.max(part_level);
            elements.push(self.set_of(&ty, &part.at)?);
        }
        let mut ctors: Vec<(String, Ty)> = Vec::new();
        let mut of_part = Vec::new();
        let mut sum_kinds = true;
        for (part, element) in parts.iter().zip(&elements) {
            let kind = match self.u.head(element) {
                Ty::Int => Ty::Int,
                Ty::Str => Ty::Str,
                Ty::Enum(index) if self.untyped_members(index) => Ty::Enum(index),
                _ => {
                    sum_kinds = false;
                    break;
                }
            };
            let known = ctors.iter().position(|(_, payload)| {
                matches!(
                    (self.u.head(payload), &kind),
                    (Ty::Int, Ty::Int) | (Ty::Str, Ty::Str) | (Ty::Enum(_), Ty::Enum(_))
                )
            });
            let index = match known {
                Some(index) => {
                    let payload = ctors[index].1.clone();
                    self.unify(&payload, &kind, &part.at)?;
                    index
                }
                None => {
                    let label = super::rule_tr2::part_label(part).unwrap_or_default();
                    let label = match (label.is_empty(), &kind) {
                        (false, _) => label,
                        (true, Ty::Int) => "Int".to_string(),
                        (true, _) => "String".to_string(),
                    };
                    ctors.push((format!("{}{label}", site.name), kind));
                    ctors.len() - 1
                }
            };
            of_part.push(index);
        }
        let int_and_string = ctors.iter().any(|(_, ty)| *ty == Ty::Int)
            && ctors.iter().any(|(_, ty)| *ty == Ty::Str);
        if !sum_kinds || ctors.len() < 2 || int_and_string {
            for (part, element) in parts.iter().zip(&elements).skip(1) {
                self.unify(&elements[0], element, &part.at)?;
            }
            let ty = Ty::Set(Box::new(elements[0].clone()));
            for node in inner {
                self.node.insert(node, ty.clone());
                self.level.insert(node, level);
            }
            return Ok(Some((ty, level)));
        }
        let sum = self.sums.len();
        self.sums.push(SumTy {
            name: site.name.clone(),
            ctors,
            tag: None,
            tr2: Some((site.def.clone(), site.at.clone())),
        });
        for (part, ctor) in parts.iter().zip(of_part) {
            self.coerce
                .insert(*part as *const Expr, Coerce::CtorSet(sum, ctor));
        }
        let ty = Ty::Set(Box::new(Ty::Sum(sum)));
        for node in inner {
            self.node.insert(node, ty.clone());
            self.level.insert(node, level);
        }
        Ok(Some((ty, level)))
    }

    pub fn sum_key(&mut self, node: *const Expr, key: &Ty, arg: &Ty, force: bool) -> Option<bool> {
        if self.plan.is_some() {
            return None;
        }
        let Ty::Sum(sum) = self.u.head(key) else {
            return None;
        };
        if self.sums[sum].tag.is_some() {
            return None;
        }
        match self.u.head(arg) {
            Ty::Var(_) if !force => Some(false),
            Ty::Var(_) | Ty::Sum(_) => None,
            other => {
                let ctor = self.ctor_of(sum, &other)?;
                self.coerce.insert(node, Coerce::Ctor(sum, ctor));
                Some(true)
            }
        }
    }
}

fn chain<'m>(e: &'m Expr, parts: &mut Vec<&'m Expr>, inner: &mut Vec<*const Expr>) {
    match &e.kind {
        super::ast::Kind::Binary(op, a, b) if op == "\\cup" => {
            inner.push(e as *const Expr);
            chain(a, parts, inner);
            chain(b, parts, inner);
        }
        _ => parts.push(e),
    }
}
