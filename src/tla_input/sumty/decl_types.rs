use super::super::Refusal;
use super::super::annot::{AType, Annotation, Form, Mapping as AMapping, Payload as APayload};
use super::super::load::Model;
use super::decl::{CtorDecl, Mapping, Payload, SumDecl, Tables};
use super::ty::{Nil, STy};

type R<T> = Result<T, Refusal>;

impl Tables {
    pub(super) fn read_sums(&mut self, model: &Model) -> R<()> {
        let decls: Vec<_> = model
            .declared
            .iter()
            .filter_map(|item| match &item.annotation {
                Annotation::TypeDecl(decl) => Some(decl),
                _ => None,
            })
            .collect();
        for decl in &decls {
            self.sums.push(SumDecl {
                name: decl.name.clone(),
                mapping: Mapping::Kind,
                ctors: Vec::new(),
                at: decl.at.clone(),
            });
        }
        for (index, decl) in decls.iter().enumerate() {
            let refuse = |what: String| {
                Err(Refusal::unsupported(
                    decl.at.clone(),
                    &format!("the type declaration {}: {what}", decl.name),
                ))
            };
            if !decl.params.is_empty() {
                return refuse("a type with type parameters".into());
            }
            let all_fields = decl
                .ctors
                .iter()
                .all(|ctor| matches!(ctor.payload, APayload::Fields(_)));
            let mapping = match &decl.mapping {
                Some(AMapping::Tag(field)) => Mapping::Tag(Some(field.clone())),
                Some(AMapping::Fields) => Mapping::Tag(None),
                Some(AMapping::Position) => Mapping::Position,
                Some(AMapping::Kind) => Mapping::Kind,
                None if all_fields => Mapping::Tag(Some("type".into())),
                None => Mapping::Kind,
            };
            let mut ctors = Vec::new();
            for ctor in &decl.ctors {
                let payload = match &ctor.payload {
                    APayload::None if matches!(mapping, Mapping::Tag(Some(_))) => {
                        Payload::Fields(Vec::new())
                    }
                    APayload::None => match &ctor.value {
                        Some(value) => Payload::Nil(
                            self.atoms
                                .iter()
                                .position(|atom| atom.name == *value)
                                .expect("an atom of every fieldless constructor with `as`"),
                        ),
                        None => {
                            return refuse(format!(
                                "the constructor {} has no `as` value",
                                ctor.name
                            ));
                        }
                    },
                    APayload::One(aty) => Payload::One(self.aty(aty)?),
                    APayload::Fields(fields) => Payload::Fields(
                        fields
                            .iter()
                            .map(|(field, aty)| Ok((field.clone(), self.aty(aty)?)))
                            .collect::<R<_>>()?,
                    ),
                };
                let tag = match (&mapping, &ctor.payload) {
                    (Mapping::Tag(Some(_)), APayload::Fields(_) | APayload::None) => Some(
                        ctor.value
                            .clone()
                            .map(|value| value.trim_matches('"').to_string())
                            .unwrap_or_else(|| ctor.name.clone()),
                    ),
                    _ => None,
                };
                ctors.push(CtorDecl {
                    name: ctor.name.clone(),
                    payload,
                    tag,
                });
            }
            self.sums[index].mapping = mapping;
            self.sums[index].ctors = ctors;
            if let Err(why) = super::limits::check_sum(self, index) {
                return refuse(why);
            }
        }
        Ok(())
    }

    pub fn aty(&self, aty: &AType) -> R<STy> {
        let not_built = |what: &str| {
            Err(Refusal::unsupported(
                aty.at.clone(),
                &format!(
                    "the type {aty}: {what} (not supported yet for a model that declares a sum)"
                ),
            ))
        };
        let boxed = |me: &Self, item: &AType| me.aty(item).map(Box::new);
        Ok(match &aty.form {
            Form::Int => STy::Int,
            Form::Bool => STy::Bool,
            Form::Str => STy::Str,
            Form::Set(item) => STy::Set(boxed(self, item)?),
            Form::List(item) => STy::Seq(boxed(self, item)?),
            Form::Map(key, value) => STy::Map(boxed(self, key)?, boxed(self, value)?),
            Form::Tuple(items) => {
                STy::Tuple(items.iter().map(|item| self.aty(item)).collect::<R<_>>()?)
            }
            Form::Record(fields) => STy::Record(
                fields
                    .iter()
                    .map(|(field, item)| Ok((field.clone(), self.aty(item)?)))
                    .collect::<R<_>>()?,
            ),
            Form::Option(item) => {
                let Some(none) = self.none else {
                    return not_built("an Option with no none declaration");
                };
                let payload = self.aty(item)?;
                if let Err(why) = super::limits::none_condition(self, none, &payload) {
                    return Err(Refusal::unsupported(aty.at.clone(), &why));
                }
                STy::Opt(Box::new(payload), Nil::Atom(none))
            }
            Form::Name(name, args) if args.is_empty() => {
                if let Some(sum) = self.sums.iter().position(|sum| sum.name == *name) {
                    return Ok(STy::Sum(sum));
                }
                match (self.consts.get(name), self.subst_refused.get(name)) {
                    (Some(STy::Set(element)), _) => (**element).clone(),
                    (_, Some(why)) => {
                        return Err(Refusal::unsupported(
                            aty.at.clone(),
                            &format!(
                                "the type {name}: the cfg substitutes {name}, and only a set literal of constants bound to their own model values is a type: {why}"
                            ),
                        ));
                    }
                    _ => return not_built(&format!("{name} is not a declared type or a cfg set")),
                }
            }
            Form::Name(..) | Form::Fn(..) | Form::Range(..) => return not_built("this form"),
        })
    }

    pub fn deepest(&self) -> usize {
        let payloads: Vec<STy> = self
            .sums
            .iter()
            .flat_map(|sum| (0..sum.ctors.len()).map(move |ctor| sum.value_ty(ctor)))
            .collect();
        let mut types: Vec<&STy> = payloads.iter().collect();
        types.extend(self.consts.values());
        types.extend(self.vars.iter().flatten().map(|(ty, _)| ty));
        for (params, result, _) in self.sigs.values() {
            types.extend(params.iter().flatten());
            types.extend(result.iter());
        }
        types.into_iter().map(STy::depth).max().unwrap_or(0)
    }
}
