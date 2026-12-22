use super::cfg::Value;
use super::emit::Emitter;
use super::names::snake;
use super::scope::Global;
use super::types::{SHAPE, Ty};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shape {
    Int,
    Bool,
    Str,
    Enum(Vec<(String, String)>),
    Set(Box<Shape>),
    Seq(Box<Shape>),
    Map(Box<Shape>, Box<Shape>),
    Tuple(Vec<Shape>),
    Record {
        fields: Vec<(String, String, Shape)>,
        shaped: bool,
    },
    Opt {
        none: Option<String>,
        payload: Box<Shape>,
    },
    Sum(Vec<(String, Ctor)>),
    Unmapped(String),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ctor {
    Kind(Shape),
    Fields {
        tag: Option<(String, String)>,
        fields: Vec<(String, String, Shape)>,
    },
    Atom(String),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TraceMap {
    pub variables: Vec<(String, String, Shape)>,
    pub init: Option<String>,
    pub next: Option<String>,
    pub declare: Vec<String>,
}

impl<'m> Emitter<'m> {
    pub(super) fn trace_map(&self) -> TraceMap {
        let mut declare = Vec::new();
        let variables = self
            .model
            .variables
            .iter()
            .enumerate()
            .map(|(index, (name, _))| {
                let talia = self.global.get(name).cloned().unwrap_or_default();
                let shape = self.shape(&self.inf.vars[index], &mut declare);
                (talia, name.clone(), shape)
            })
            .collect();
        let name = |e: Option<&super::ast::Expr>| match e.map(|e| &e.kind) {
            Some(super::ast::Kind::Name(name, args)) if args.is_empty() => Some(name.clone()),
            _ => None,
        };
        TraceMap {
            variables,
            init: name(self.init_formula),
            next: name(self.step_formula),
            declare,
        }
    }

    fn shape(&self, ty: &Ty, declare: &mut Vec<String>) -> Shape {
        let boxed = |ty: &Ty, declare: &mut Vec<String>| Box::new(self.shape(ty, declare));
        match self.inf.u.resolve(ty) {
            Ty::Int => Shape::Int,
            Ty::Bool => Shape::Bool,
            Ty::Str => Shape::Str,
            Ty::Enum(index) => self.enum_shape(index, declare),
            Ty::Set(inner) => Shape::Set(boxed(&inner, declare)),
            Ty::Seq(inner) => Shape::Seq(boxed(&inner, declare)),
            Ty::Map(key, value) => Shape::Map(boxed(&key, declare), boxed(&value, declare)),
            Ty::Tuple(items) => {
                Shape::Tuple(items.iter().map(|item| self.shape(item, declare)).collect())
            }
            Ty::Record(fields) => Shape::Record {
                shaped: fields.contains_key(SHAPE),
                fields: self.fields(&fields, declare),
            },
            Ty::Opt(payload) => Shape::Opt {
                none: (self.inf.nones.len() == 1)
                    .then(|| self.inf.nones.iter().next().cloned())
                    .flatten(),
                payload: boxed(&payload, declare),
            },
            Ty::Sum(index) => {
                let sum = &self.inf.sums[index];
                let plan = self.inf.plan.clone();
                let ctors = sum.ctors.iter().enumerate().map(|(at, (ctor, payload))| {
                    let atom = plan.as_ref().and_then(|plan| {
                        match plan.tables.sums.get(index)?.ctors.get(at)?.payload {
                            super::sumty::Payload::Nil(atom) => {
                                Some(plan.tables.atoms[atom].name.clone())
                            }
                            _ => None,
                        }
                    });
                    if let Some(name) = atom {
                        return (ctor.clone(), Ctor::Atom(name));
                    }
                    let form = match (&sum.tag, self.inf.u.resolve(payload)) {
                        (Some((field, tags)), Ty::Record(fields)) => Ctor::Fields {
                            tag: (!field.is_empty()).then(|| (field.clone(), tags[at].clone())),
                            fields: self.fields(&fields, declare),
                        },
                        (_, payload) => Ctor::Kind(self.shape(&payload, declare)),
                    };
                    (ctor.clone(), form)
                });
                Shape::Sum(ctors.collect())
            }
            Ty::Var(_) => Shape::Unmapped("a value whose type the import left open".into()),
        }
    }

    fn fields(
        &self,
        fields: &std::collections::BTreeMap<String, Ty>,
        declare: &mut Vec<String>,
    ) -> Vec<(String, String, Shape)> {
        fields
            .iter()
            .filter(|(field, _)| *field != SHAPE)
            .map(|(field, ty)| (snake(field), field.clone(), self.shape(ty, declare)))
            .collect()
    }

    fn enum_shape(&self, index: usize, declare: &mut Vec<String>) -> Shape {
        let model = self.model;
        let mut ctors = Vec::new();
        for member in &self.inf.enums[self.inf.u.enum_root(index)].members {
            let Some(ctor) = self.ctor.get(member) else {
                return Shape::Unmapped(format!("the model value {member} has no constructor"));
            };
            let declared = model.constants.iter().any(|(name, _, _)| name == member);
            let bound = matches!(
                model.global(member, &model.root_place),
                Ok(Global::Const(_, Value::Model(value))) if value == member
            );
            let other = model.defs.contains_key(member)
                || model.variables.iter().any(|(name, _)| name == member);
            if (declared && !bound) || (!declared && other) {
                return Shape::Unmapped(format!(
                    "the model value {member} has the name of a constant, a variable or a definition of the spec"
                ));
            }
            if !declared && !declare.contains(member) {
                declare.push(member.clone());
            }
            ctors.push((ctor.clone(), member.clone()));
        }
        Shape::Enum(ctors)
    }
}
