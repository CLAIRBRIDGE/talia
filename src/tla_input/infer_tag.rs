use super::Refusal;
use super::annot::{Payload, TypeDecl};
use super::ast::{Expr, Kind};
use super::infer::{IResult, Infer};
use super::infer_opt::Coerce;
use super::infer_sum::SumTy;
use super::types::Ty;
use std::collections::BTreeMap;

impl<'m> Infer<'m> {
    pub(super) fn tag_decl(&mut self, decl: &TypeDecl, field: &str) -> IResult<SumTy> {
        let refuse = |what: String| {
            Err(Refusal::unsupported(
                decl.at.clone(),
                &format!(
                    "the type declaration {}: {what}; the value mapping by tag is built for constructors with named fields and a string tag",
                    decl.name
                ),
            ))
        };
        if !decl.params.is_empty() {
            return refuse("a type with type parameters".into());
        }
        let by_fields = field.is_empty();
        let mut ctors = Vec::new();
        let mut tags = Vec::new();
        for ctor in &decl.ctors {
            if by_fields
                && (ctor.value.is_some()
                    || !matches!(&ctor.payload, Payload::Fields(fields) if !fields.is_empty()))
            {
                return refuse(format!(
                    "the constructor {} has no fields or an `as` value, which a sum by fields cannot read",
                    ctor.name
                ));
            }
            let fields = match &ctor.payload {
                Payload::Fields(fields) => fields.as_slice(),
                Payload::None => &[],
                Payload::One(_) => {
                    return refuse(format!(
                        "the constructor {} has an unnamed payload",
                        ctor.name
                    ));
                }
            };
            let tag = match &ctor.value {
                None => ctor.name.clone(),
                Some(text) if text.len() >= 2 && text.starts_with('"') && text.ends_with('"') => {
                    text[1..text.len() - 1].to_string()
                }
                Some(text) => {
                    return refuse(format!(
                        "the constructor {} has the tag {text}, which is not a string",
                        ctor.name
                    ));
                }
            };
            let mut payload = BTreeMap::new();
            for (name, ty) in fields {
                if name == field {
                    return refuse(format!(
                        "the constructor {} has a field named like the tag",
                        ctor.name
                    ));
                }
                payload.insert(name.clone(), self.declared_ty(ty, &BTreeMap::new())?);
            }
            ctors.push((ctor.name.clone(), Ty::Record(payload)));
            tags.push(tag);
        }
        Ok(SumTy {
            name: decl.name.clone(),
            ctors,
            tag: Some((field.to_string(), tags)),
            tr2: None,
        })
    }

    pub(super) fn coerce_tag_eq(&mut self, sum: usize, value: &'m Expr) -> IResult<bool> {
        let Some((field, tags)) = self.sums[sum].tag.clone() else {
            return Ok(false);
        };
        let name = self.sums[sum].name.clone();
        let Kind::Record(fields) = &value.kind else {
            return Err(Refusal::unsupported(
                value.at.clone(),
                &format!(
                    "a value of the type {name} that is not a record literal (the import chooses the constructor of a sum by tag at the literal)"
                ),
            ));
        };
        if field.is_empty() {
            return self.coerce_fields_eq(sum, value, fields);
        }
        let Some((_, tag)) = fields.iter().find(|(known, _)| *known == field) else {
            return Err(Refusal::annotation(
                value.at.clone(),
                &format!("the record has no field {field}, the tag of {name}"),
            ));
        };
        let Kind::Str(tag) = &tag.kind else {
            return Err(Refusal::annotation(
                tag.at.clone(),
                &format!(
                    "the field {field} of this record is not a string literal. The importer cannot choose a constructor of {name}."
                ),
            ));
        };
        let Some(ctor) = tags.iter().position(|known| known == tag) else {
            return Err(Refusal::annotation(
                value.at.clone(),
                &format!(
                    "the record has the tag \"{tag}\". {name} has no constructor with that tag."
                ),
            ));
        };
        let Ty::Record(payload) = self.sums[sum].ctors[ctor].1.clone() else {
            unreachable!("a constructor by tag holds a record")
        };
        let given: Vec<&String> = fields
            .iter()
            .map(|(known, _)| known)
            .filter(|known| **known != field)
            .collect();
        if given.len() != payload.len() || given.iter().any(|known| !payload.contains_key(*known)) {
            let names = |list: Vec<&String>| {
                list.iter()
                    .map(|name| name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            return Err(Refusal::annotation(
                value.at.clone(),
                &format!(
                    "the record for {} has the fields {}. {} needs {}.",
                    self.sums[sum].ctors[ctor].0,
                    names(given),
                    self.sums[sum].ctors[ctor].0,
                    names(payload.keys().collect())
                ),
            ));
        }
        self.payload_fields(sum, ctor, value, fields)
    }

    fn coerce_fields_eq(
        &mut self,
        sum: usize,
        value: &'m Expr,
        fields: &'m [(String, Expr)],
    ) -> IResult<bool> {
        let given: std::collections::BTreeSet<&String> =
            fields.iter().map(|(known, _)| known).collect();
        let found = self.sums[sum].ctors.iter().position(|(_, payload)| {
            matches!(payload, Ty::Record(declared) if declared.len() == given.len() && given.iter().all(|known| declared.contains_key(*known)))
        });
        let Some(ctor) = found else {
            let names: Vec<&str> = given.iter().map(|name| name.as_str()).collect();
            return Err(Refusal::annotation(
                value.at.clone(),
                &format!(
                    "the record has the fields {}. No constructor of {} has these fields.",
                    names.join(", "),
                    self.sums[sum].name
                ),
            ));
        };
        self.payload_fields(sum, ctor, value, fields)
    }

    fn payload_fields(
        &mut self,
        sum: usize,
        ctor: usize,
        value: &'m Expr,
        fields: &'m [(String, Expr)],
    ) -> IResult<bool> {
        let Ty::Record(payload) = self.sums[sum].ctors[ctor].1.clone() else {
            unreachable!("a constructor by tag holds a record")
        };
        for (known, item) in fields {
            if let Some(ty) = payload.get(known) {
                let found = self
                    .node
                    .get(&(item as *const Expr))
                    .cloned()
                    .unwrap_or_else(|| self.u.fresh());
                self.unify(ty, &found, &item.at)?;
            }
        }
        self.coerce
            .insert(value as *const Expr, Coerce::TagRecord(sum, ctor));
        Ok(true)
    }

    pub(super) fn tag_field(
        &mut self,
        e: &'m Expr,
        record: &Ty,
        field: &str,
    ) -> IResult<Option<Ty>> {
        if self.plan.is_some() {
            return Ok(None);
        }
        let Ty::Sum(sum) = self.u.head(record) else {
            return Ok(None);
        };
        let Some((tag, _)) = self.sums[sum].tag.clone() else {
            return Ok(None);
        };
        if !tag.is_empty() && field == tag {
            self.coerce
                .insert(e as *const Expr, Coerce::TagField(sum, false));
            return Ok(Some(Ty::Str));
        }
        let result = self.u.fresh();
        let mut missing = false;
        let mut found = false;
        for (_, payload) in self.sums[sum].ctors.clone() {
            let Ty::Record(fields) = payload else {
                unreachable!("a constructor by tag holds a record")
            };
            match fields.get(field) {
                Some(ty) => {
                    found = true;
                    self.unify(&result, ty, &e.at)?;
                }
                None => missing = true,
            }
        }
        if !found {
            return Err(Refusal::unsupported(
                e.at.clone(),
                &format!(
                    "a read of the field {field}, which no constructor of {} has",
                    self.sums[sum].name
                ),
            ));
        }
        self.coerce
            .insert(e as *const Expr, Coerce::TagField(sum, missing));
        Ok(Some(result))
    }
}
