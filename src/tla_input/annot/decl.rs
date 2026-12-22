use super::super::Refusal;
use super::lex::T;
use super::parse::P;
use super::{Annotation, Ctor, Mapping, Payload, TypeDecl};

type R<T> = Result<T, Refusal>;

impl P<'_> {
    pub(super) fn declaration(&mut self, outer: usize) -> R<Annotation> {
        if self.is_word("none") {
            self.bump();
            return Ok(match &self.peek().t {
                T::Name(name) => {
                    let name = name.clone();
                    self.bump();
                    Annotation::None(Some(name))
                }
                _ => Annotation::None(None),
            });
        }
        if !self.is_word("type") {
            return Err(self.expected("\"type\" or \"none\"", outer));
        }
        let here = self.peek().start;
        self.bump();
        let at = self.peek().at.clone();
        let name = self.name(here, "a type name")?;
        let mut params = Vec::new();
        if self.eat("(") {
            params.push(self.name(here, "a type variable")?);
            while self.eat(",") {
                params.push(self.name(here, "a type variable")?);
            }
            self.expect(")", here)?;
        }
        self.expect("=", here)?;
        let mut ctors = vec![self.ctor(here)?];
        while self.eat("|") {
            ctors.push(self.ctor(here)?);
        }
        let mapping = if self.is_word("by") {
            self.bump();
            Some(
                match self
                    .name(here, "\"tag\", \"fields\", \"position\" or \"kind\"")?
                    .as_str()
                {
                    "tag" => Mapping::Tag(self.name(here, "a field name")?),
                    "fields" => Mapping::Fields,
                    "position" => Mapping::Position,
                    "kind" => Mapping::Kind,
                    _ => {
                        self.i -= 1;
                        return Err(
                            self.expected("\"tag\", \"fields\", \"position\" or \"kind\"", here)
                        );
                    }
                },
            )
        } else {
            None
        };
        Ok(Annotation::TypeDecl(TypeDecl {
            name,
            params,
            ctors,
            mapping,
            at,
        }))
    }

    fn ctor(&mut self, outer: usize) -> R<Ctor> {
        let at = self.peek().at.clone();
        let name = self.name(outer, "a constructor")?;
        let mut payload = Payload::None;
        if self.eat("(") {
            let fields_ahead = matches!(self.peek().t, T::Name(_))
                && self.toks.get(self.i + 1).map(|token| &token.t) == Some(&T::Sym(":"));
            payload = if fields_ahead {
                Payload::Fields(self.fields(outer)?)
            } else {
                Payload::One(self.ty(outer)?)
            };
            self.expect(")", outer)?;
        }
        let value = if self.is_word("as") {
            self.bump();
            let token = self.peek().clone();
            match token.t {
                T::Name(_) | T::Str(_) | T::Int(_) | T::Sym("<<>>") => {
                    self.bump();
                    Some(self.text[token.start..token.end].to_string())
                }
                _ => return Err(self.expected("a TLA+ value", outer)),
            }
        } else {
            None
        };
        Ok(Ctor {
            name,
            payload,
            value,
            at,
        })
    }
}
