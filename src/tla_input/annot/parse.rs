use super::super::{Place, Refusal};
use super::lex::{T, Tk, lex};
use super::{AType, Annotation, Bound, Form, Signature, error};

type R<T> = Result<T, Refusal>;

pub(super) struct P<'a> {
    pub(super) text: &'a str,
    pub(super) toks: Vec<Tk>,
    pub(super) i: usize,
    end: &'static str,
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub name: Option<(String, Place)>,
    pub annotation: Annotation,
    pub at: Place,
}

pub fn parse_comment(body: &str, start: &Place) -> Option<R<(Annotation, Place)>> {
    let marker = body.find("@talia")?;
    if !body[..marker].trim().is_empty() {
        return None;
    }
    let after = marker + "@talia".len();
    let next = body[after..].chars().next();
    if !matches!(next, Some(':')) && !next.is_some_and(char::is_whitespace) {
        return None;
    }
    let from = if next == Some(':') { after + 1 } else { after };
    let mut text = body.to_string();
    if let Some(stripped) = text.trim_end().strip_suffix("*)") {
        text = stripped.to_string();
    }
    if next == Some(':')
        && let Some(measure) = text[from..].trim_start().strip_prefix("decreases")
        && measure.starts_with(char::is_whitespace)
        && !measure.trim().is_empty()
    {
        return Some(Ok((
            Annotation::Decreases(
                measure.trim().to_string(),
                offset_place(&text, text.len() - measure.trim_start().len(), start),
            ),
            start.clone(),
        )));
    }
    Some((|| {
        let mut parser = P {
            text: &text,
            toks: lex(&text, from, start)?,
            i: 0,
            end: "the end of the comment",
        };
        let at = parser.peek().at.clone();
        let annotation = if next == Some(':') {
            if parser.signature_ahead() {
                Annotation::Signature(parser.signature(marker)?)
            } else {
                Annotation::Type(parser.ty(marker)?)
            }
        } else {
            parser.declaration(marker)?
        };
        parser.finish(marker)?;
        Ok((annotation, at))
    })())
}

pub fn parse_entry(file: &str, line: usize, text: &str) -> Option<R<Entry>> {
    let start = Place::new(file, line, 1);
    if text.trim_start().starts_with('#') {
        return None;
    }
    if let Some((name, payload)) = text.split_once(':')
        && let Some(measure) = payload.trim_start().strip_prefix("decreases")
        && (measure.is_empty() || measure.starts_with(char::is_whitespace))
    {
        return Some((|| {
            let name = name.trim();
            let mut parser = P {
                text: name,
                toks: lex(name, 0, &start)?,
                i: 0,
                end: "the end of the line",
            };
            let target = parser.name(0, "an operator name")?;
            parser.finish(0)?;
            let col = text.find(name).unwrap_or(0) + 1;
            let at = Place::new(file, line, col);
            let measure_at = offset_place(text, text.len() - measure.trim_start().len(), &start);
            let measure = measure.trim();
            if measure.is_empty() {
                return Err(error(&at, "expected a measure after decreases"));
            }
            Ok(Entry {
                name: Some((target, at.clone())),
                annotation: Annotation::Decreases(measure.into(), measure_at),
                at,
            })
        })());
    }
    let toks = match lex(text, 0, &start) {
        Ok(toks) => toks,
        Err(refusal) => return Some(Err(refusal)),
    };
    if toks[0].t == T::End {
        return None;
    }
    let mut parser = P {
        text,
        toks,
        i: 0,
        end: "the end of the line",
    };
    Some((|| {
        let at = parser.peek().at.clone();
        let declaration = matches!(&parser.peek().t, T::Name(word) if word == "type" || word == "none")
            && !matches!(parser.toks[1].t, T::Sym(":") | T::Sym("("));
        let entry = if declaration {
            Entry {
                name: None,
                annotation: parser.declaration(0)?,
                at,
            }
        } else {
            let mut name = parser.name(0, "a name")?;
            while parser.peek().t == T::Sym(".") {
                parser.bump();
                name = format!("{name}.{}", parser.name(0, "a name")?);
            }
            let annotation = if parser.peek().t == T::Sym("(") {
                Annotation::Signature(parser.signature(0)?)
            } else {
                parser.expect(":", 0)?;
                Annotation::Type(parser.ty(0)?)
            };
            Entry {
                name: Some((name, at.clone())),
                annotation,
                at,
            }
        };
        parser.finish(0)?;
        Ok(entry)
    })())
}

fn offset_place(text: &str, offset: usize, start: &Place) -> Place {
    let mut at = start.clone();
    for ch in text[..offset].chars() {
        if ch == '\n' {
            at.line += 1;
            at.col = 1;
        } else {
            at.col += 1;
        }
    }
    at
}

impl P<'_> {
    pub(super) fn peek(&self) -> &Tk {
        &self.toks[self.i]
    }
    pub(super) fn bump(&mut self) -> Tk {
        let token = self.toks[self.i].clone();
        if self.i + 1 < self.toks.len() {
            self.i += 1;
        }
        token
    }
    pub(super) fn is(&self, symbol: &str) -> bool {
        matches!(self.peek().t, T::Sym(found) if found == symbol)
    }
    pub(super) fn is_word(&self, word: &str) -> bool {
        matches!(&self.peek().t, T::Name(found) if found == word)
    }
    pub(super) fn eat(&mut self, symbol: &str) -> bool {
        let found = self.is(symbol);
        if found {
            self.bump();
        }
        found
    }
    fn found(&self) -> String {
        let token = self.peek();
        match token.t {
            T::End => self.end.into(),
            _ => format!("\"{}\"", &self.text[token.start..token.end]),
        }
    }
    pub(super) fn expected(&self, what: &str, outer: usize) -> Refusal {
        let after = self.text[outer..self.peek().start].trim();
        error(
            &self.peek().at,
            format!("expected {what} after \"{after}\", found {}", self.found()),
        )
    }
    pub(super) fn expect(&mut self, symbol: &str, outer: usize) -> R<()> {
        if self.eat(symbol) {
            Ok(())
        } else {
            Err(self.expected(&format!("\"{symbol}\""), outer))
        }
    }
    pub(super) fn name(&mut self, outer: usize, what: &str) -> R<String> {
        match &self.peek().t {
            T::Name(name) => {
                let name = name.clone();
                self.bump();
                Ok(name)
            }
            _ => Err(self.expected(what, outer)),
        }
    }
    fn finish(&self, outer: usize) -> R<()> {
        match self.peek().t {
            T::End => Ok(()),
            _ => Err(self.expected(self.end, outer)),
        }
    }

    fn signature_ahead(&self) -> bool {
        if !self.is("(") {
            return false;
        }
        let at = |k: usize| self.toks.get(self.i + k).map(|token| &token.t);
        if at(1) == Some(&T::Sym(")")) {
            return true;
        }
        if matches!(at(1), Some(T::Name(_))) && at(2) == Some(&T::Sym(":")) {
            return true;
        }
        self.after_close() == Some(&T::Sym("->"))
    }

    fn after_close(&self) -> Option<&T> {
        let mut depth = 0usize;
        for (k, token) in self.toks[self.i..].iter().enumerate() {
            match token.t {
                T::Sym("(") => depth += 1,
                T::Sym(")") => {
                    depth -= 1;
                    if depth == 0 {
                        return self.toks.get(self.i + k + 1).map(|token| &token.t);
                    }
                }
                T::End => return None,
                _ => {}
            }
        }
        None
    }

    pub(super) fn ty(&mut self, outer: usize) -> R<AType> {
        let mut ty = self.base(outer)?;
        while self.is("?") {
            self.bump();
            let at = ty.at.clone();
            ty = AType {
                form: Form::Option(Box::new(ty)),
                at,
            };
        }
        Ok(ty)
    }

    fn range_ahead(&self) -> bool {
        let next = self.toks.get(self.i + 1).map(|token| &token.t);
        let bound_op = |t: Option<&T>| matches!(t, Some(T::Sym(".." | "+" | "-" | "*")));
        match &self.peek().t {
            T::Int(_) => true,
            T::Sym("-") => true,
            T::Name(_) => bound_op(next),
            T::Sym("(") => bound_op(self.after_close()),
            _ => false,
        }
    }

    fn base(&mut self, outer: usize) -> R<AType> {
        let start = self.peek().clone();
        let at = start.at.clone();
        let here = start.start;
        let make = |form: Form| -> R<AType> { Ok(AType { form, at }) };
        if self.range_ahead() {
            let low = self.bound(outer)?;
            self.expect("..", here)?;
            let high = self.bound(here)?;
            return make(Form::Range(low, high));
        }
        if self.eat("(") {
            let mut items = vec![self.ty(here)?];
            while self.eat(",") {
                items.push(self.ty(here)?);
            }
            if items.len() < 2 {
                return Err(self.expected("\",\"", here));
            }
            self.expect(")", here)?;
            return make(Form::Tuple(items));
        }
        if self.eat("[") {
            let fields = self.fields(here)?;
            self.expect("]", here)?;
            return make(Form::Record(fields));
        }
        let T::Name(name) = &start.t else {
            return Err(self.expected("a type", outer));
        };
        let name = name.clone();
        self.bump();
        let one = |parser: &mut Self| -> R<Box<AType>> {
            parser.expect("(", here)?;
            let inner = parser.ty(here)?;
            parser.expect(")", here)?;
            Ok(Box::new(inner))
        };
        let form = match name.as_str() {
            "Int" => Form::Int,
            "Bool" => Form::Bool,
            "String" => Form::Str,
            "Set" => Form::Set(one(self)?),
            "List" => Form::List(one(self)?),
            "Option" => Form::Option(one(self)?),
            "Map" => {
                self.expect("(", here)?;
                let key = self.ty(here)?;
                self.expect(",", here)?;
                let value = self.ty(here)?;
                self.expect(")", here)?;
                Form::Map(Box::new(key), Box::new(value))
            }
            "fn" => {
                self.expect("(", here)?;
                let mut params = Vec::new();
                if !self.is(")") {
                    params.push(self.ty(here)?);
                    while self.eat(",") {
                        params.push(self.ty(here)?);
                    }
                }
                self.expect(")", here)?;
                self.expect("->", here)?;
                Form::Fn(params, Box::new(self.ty(here)?))
            }
            _ => {
                let mut args = Vec::new();
                if self.eat("(") {
                    args.push(self.ty(here)?);
                    while self.eat(",") {
                        args.push(self.ty(here)?);
                    }
                    self.expect(")", here)?;
                }
                Form::Name(name, args)
            }
        };
        make(form)
    }

    pub(super) fn fields(&mut self, outer: usize) -> R<Vec<(String, AType)>> {
        let mut fields = Vec::new();
        loop {
            let name = self.name(outer, "a field name")?;
            self.expect(":", outer)?;
            fields.push((name, self.ty(outer)?));
            if !self.eat(",") {
                return Ok(fields);
            }
        }
    }

    fn bound(&mut self, outer: usize) -> R<Bound> {
        let mut left = self.term(outer)?;
        while self.is("+") || self.is("-") {
            let op = if self.is("+") { '+' } else { '-' };
            self.bump();
            left = Bound::Op(op, Box::new(left), Box::new(self.term(outer)?));
        }
        Ok(left)
    }

    fn term(&mut self, outer: usize) -> R<Bound> {
        let mut left = self.atom(outer)?;
        while self.eat("*") {
            left = Bound::Op('*', Box::new(left), Box::new(self.atom(outer)?));
        }
        Ok(left)
    }

    fn atom(&mut self, outer: usize) -> R<Bound> {
        let token = self.peek().clone();
        match token.t {
            T::Int(value) => {
                self.bump();
                Ok(Bound::Int(value))
            }
            T::Name(name) => {
                self.bump();
                Ok(Bound::Name(name, token.at))
            }
            T::Sym("-") => {
                self.bump();
                let inner = self.atom(outer)?;
                Ok(Bound::Op('-', Box::new(Bound::Int(0)), Box::new(inner)))
            }
            T::Sym("(") => {
                self.bump();
                let inner = self.bound(outer)?;
                self.expect(")", outer)?;
                Ok(inner)
            }
            _ => Err(self.expected("an integer or a CONSTANT", outer)),
        }
    }

    pub(super) fn signature(&mut self, outer: usize) -> R<Signature> {
        let here = self.peek().start;
        self.expect("(", outer)?;
        let mut params = Vec::new();
        if !self.is(")") {
            loop {
                let named = matches!(self.peek().t, T::Name(_))
                    && self.toks.get(self.i + 1).map(|token| &token.t) == Some(&T::Sym(":"));
                let name = if named {
                    let name = self.name(here, "a parameter")?;
                    self.bump();
                    Some(name)
                } else {
                    None
                };
                params.push((name, self.ty(here)?));
                if !self.eat(",") {
                    break;
                }
            }
        }
        self.expect(")", here)?;
        let result = if self.eat("->") {
            Some(self.ty(here)?)
        } else {
            None
        };
        Ok(Signature { params, result })
    }
}
