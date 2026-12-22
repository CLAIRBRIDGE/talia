use super::ast::{Def, DefBody, Instance, Module, Unit};
use super::lexer::{Tok, Token};
use super::{Place, Refusal};

mod declarations;
mod retained;
mod skipped;
pub(crate) use retained::{ParsedActual, ParsedHeader, ParsedUnit, RetainedSyntax};

pub type PResult<T> = Result<T, Refusal>;

pub struct Parser {
    pub(super) file: String,
    pub(super) tokens: Vec<Token>,
    pub(super) at: usize,
    pub(super) fences: Vec<usize>,
    pub(super) extra: Vec<Def>,
    pub(super) scope_mode: bool,
    pub(super) retained: Option<RetainedSyntax>,
    pub(super) depth: usize,
}

impl Parser {
    pub fn new(file: &str, tokens: Vec<Token>) -> Self {
        let tokens = super::cast::parser_tokens(tokens);
        Self {
            file: file.into(),
            tokens,
            at: 0,
            fences: Vec::new(),
            extra: Vec::new(),
            scope_mode: false,
            retained: None,
            depth: 0,
        }
    }

    pub(super) fn peek(&self) -> Option<&Token> {
        let token = self.tokens.get(self.at)?;
        let fence = self.fences.last().copied().unwrap_or(0);
        if token.col <= fence || matches!(token.tok, Tok::Dashes | Tok::Equals) {
            return None;
        }
        Some(token)
    }

    pub(super) fn peek_at(&self, ahead: usize) -> Option<&Token> {
        self.tokens.get(self.at + ahead)
    }

    pub(super) fn adjacent(&self) -> bool {
        match (
            self.at.checked_sub(1).and_then(|i| self.tokens.get(i)),
            self.tokens.get(self.at),
        ) {
            (Some(previous), Some(next)) => previous.line == next.line,
            _ => false,
        }
    }

    pub(super) fn bump(&mut self) {
        self.at += 1;
    }

    pub(super) fn place_here(&self) -> Place {
        match self.tokens.get(self.at).or(self.tokens.last()) {
            Some(token) => token.place(&self.file),
            None => Place::new(&self.file, 1, 1),
        }
    }

    pub(super) fn syntax_here(&self, message: &str) -> Refusal {
        Refusal::syntax(self.place_here(), message)
    }

    pub(super) fn syntax_at(&self, at: &Place, message: &str) -> Refusal {
        Refusal::syntax(at.clone(), message)
    }

    pub(super) fn need(&self, what: &str) -> PResult<Token> {
        self.peek()
            .cloned()
            .ok_or_else(|| self.syntax_here(&format!("expected {what}")))
    }

    pub(super) fn eat_op(&mut self, symbol: &str) -> bool {
        if self.peek().is_some_and(|token| token.is_op(symbol)) {
            self.bump();
            true
        } else {
            false
        }
    }

    pub(super) fn expect_op(&mut self, symbol: &str) -> PResult<()> {
        if self.eat_op(symbol) {
            Ok(())
        } else {
            Err(self.syntax_here(&format!("expected {symbol}")))
        }
    }

    pub(super) fn expect_word(&mut self, word: &str) -> PResult<()> {
        if self.peek().is_some_and(|token| token.is_word(word)) {
            self.bump();
            Ok(())
        } else {
            Err(self.syntax_here(&format!("expected {word}")))
        }
    }

    pub(super) fn word(&mut self, what: &str) -> PResult<String> {
        match self.peek().map(|token| token.tok.clone()) {
            Some(Tok::Word(word)) => {
                self.bump();
                Ok(word)
            }
            _ => Err(self.syntax_here(&format!("expected {what}"))),
        }
    }

    pub fn module(&mut self) -> PResult<Module> {
        while self.at < self.tokens.len() && self.tokens[self.at].tok != Tok::Dashes {
            self.at += 1;
        }
        if self.at >= self.tokens.len() {
            return Err(self.syntax_here("no ---- MODULE Name ---- line"));
        }
        self.at += 1;
        let at = self.place_here();
        self.expect_word("MODULE")?;
        let name = self.word("a module name")?;
        if self.tokens.get(self.at).map(|token| &token.tok) != Some(&Tok::Dashes) {
            return Err(self.syntax_here("expected ---- after the module name"));
        }
        self.at += 1;
        let mut extends = Vec::new();
        if self.peek().is_some_and(|token| token.is_word("EXTENDS")) {
            self.bump();
            loop {
                let place = self.place_here();
                extends.push((self.word("a module name")?, place));
                if !self.eat_op(",") {
                    break;
                }
            }
        }
        let mut units = Vec::new();
        loop {
            match self.tokens.get(self.at).map(|token| token.tok.clone()) {
                None => return Err(self.syntax_here("module not closed with ====")),
                Some(Tok::Equals) => break,
                Some(Tok::Dashes) => {
                    if self
                        .tokens
                        .get(self.at + 1)
                        .is_some_and(|token| token.is_word("MODULE"))
                    {
                        self.skip_nested_module();
                        units.push(Unit::Skipped);
                    } else {
                        self.at += 1;
                    }
                }
                Some(_) => {
                    units.push(self.unit()?);
                    units.extend(self.extra.drain(..).map(Unit::Def));
                }
            }
        }
        Ok(Module {
            name,
            extends,
            units,
            at,
        })
    }

    fn skip_nested_module(&mut self) {
        while self.at < self.tokens.len() && self.tokens[self.at].tok != Tok::Equals {
            self.at += 1;
        }
        self.at += 1;
    }

    fn unit(&mut self) -> PResult<Unit> {
        let token = self.tokens[self.at].clone();
        let at = token.place(&self.file);
        let Tok::Word(word) = &token.tok else {
            if self.retained.is_some() {
                return Ok(Unit::Def(self.definition(true)?));
            }
            if let Tok::Op(_) = &token.tok {
                return Err(Refusal::unsupported(
                    at,
                    "a user prefix operator (census OP11)",
                ));
            }
            return Err(self.syntax_here("expected a definition or a declaration"));
        };
        match word.as_str() {
            "CONSTANT" | "CONSTANTS" => {
                self.bump();
                let mut names = Vec::new();
                loop {
                    let place = self.place_here();
                    let name = self.declared_name()?;
                    names.push((name.0, name.1, place));
                    if !self.eat_op(",") {
                        break;
                    }
                }
                Ok(Unit::Constants(names))
            }
            "VARIABLE" | "VARIABLES" => {
                self.bump();
                let mut names = Vec::new();
                loop {
                    let place = self.place_here();
                    names.push((self.word("a variable name")?, place));
                    if !self.eat_op(",") {
                        break;
                    }
                }
                Ok(Unit::Variables(names))
            }
            "LOCAL" => {
                self.bump();
                let mut unit = self.unit()?;
                match &mut unit {
                    Unit::Def(def) => def.local = true,
                    Unit::Instance(instance) => instance.local = true,
                    _ => {}
                }
                Ok(unit)
            }
            "INSTANCE" => {
                self.bump();
                Ok(Unit::Instance(self.instance_tail(at)?))
            }
            "RECURSIVE" => {
                self.bump();
                self.skip_declared_names()?;
                Ok(Unit::Skipped)
            }
            "ASSUME" | "ASSUMPTION" | "AXIOM" => {
                self.bump();
                let named = self.peek_at(1).is_some_and(|next| next.is_op("=="))
                    && self
                        .peek()
                        .is_some_and(|token| matches!(token.tok, Tok::Word(_)));
                let name = if named {
                    let name = self.word("a name")?;
                    self.expect_op("==")?;
                    Some(name)
                } else {
                    None
                };
                let statement = self.expr()?;
                if let Some(name) = &name {
                    self.add_statement(name, &statement);
                }
                Ok(Unit::Assume(name, statement))
            }
            "THEOREM" | "LEMMA" | "PROPOSITION" | "COROLLARY" | "USE" | "HIDE" | "PROOF" | "BY"
            | "OBVIOUS" | "OMITTED" | "QED" => {
                self.bump();
                if !matches!(word.as_str(), "USE" | "HIDE") {
                    self.named_statement();
                }
                self.skip_to_unit();
                Ok(Unit::Skipped)
            }
            _ => Ok(Unit::Def(self.definition(true)?)),
        }
    }

    fn instance_tail(&mut self, at: super::Place) -> PResult<Instance> {
        let module = self.word("a module name")?;
        let mut with = Vec::new();
        if self.peek().is_some_and(|token| token.is_word("WITH")) {
            self.bump();
            loop {
                let name_start = self.at;
                let name = match self.peek().map(|token| token.tok.clone()) {
                    Some(Tok::Word(name)) | Some(Tok::Op(name)) => name,
                    _ => return Err(self.syntax_here("expected a substitution")),
                };
                self.bump();
                self.expect_op("<-")?;
                let actual_start = self.at;
                let value = if self.retained.is_some() {
                    self.retained_actual()?
                } else {
                    self.expr()?
                };
                if let Some(syntax) = &mut self.retained {
                    syntax.actuals.push(ParsedActual {
                        name: name_start,
                        tokens: actual_start..self.at,
                    });
                }
                with.push((name, value));
                if !self.eat_op(",") {
                    break;
                }
            }
        }
        Ok(Instance {
            module,
            with,
            at,
            local: false,
        })
    }

    pub(super) fn definition(&mut self, top: bool) -> PResult<Def> {
        let start = self.at;
        let at = self.place_here();
        if self.peek().is_some_and(|token| token.is_word("LOCAL")) {
            self.bump();
        }
        let header_start = self.at;
        let mut header = self.retained.as_ref().map(|_| ParsedHeader {
            name: header_start..header_start + 1,
            params: Vec::new(),
            form: super::raw::DefinitionForm::Named,
        });
        let mut first = self.need("a definition")?;
        if self.retained.is_some() && self.dotted_minus() {
            first.tok = Tok::Op("-.".into());
            self.bump();
        }
        let mut symbol = false;
        let mut params = Vec::new();
        let mut function = None;
        let name = match (&first.tok, self.peek_at(1).map(|token| token.tok.clone())) {
            (Tok::Op(op), Some(Tok::Word(operand))) => {
                if let Some(header) = &mut header {
                    header.name = header_start..self.at + 1;
                    header.params.push((self.at + 1..self.at + 2, 0));
                    header.form = super::raw::DefinitionForm::Prefix;
                }
                symbol = true;
                self.bump();
                self.bump();
                params.push((operand, 0));
                op.clone()
            }
            (Tok::Word(left), Some(Tok::Op(op))) if op != "==" && op != "(" && op != "[" => {
                symbol = true;
                self.bump();
                self.bump();
                params.push((left.clone(), 0));
                if let Some(header) = &mut header {
                    header.name = header_start + 1..header_start + 2;
                    header.params.push((header_start..header_start + 1, 0));
                    header.form = super::raw::DefinitionForm::Postfix;
                }
                if let Some(Tok::Word(right)) = self.peek().map(|token| token.tok.clone()) {
                    if let Some(header) = &mut header {
                        header.params.push((self.at..self.at + 1, 0));
                        header.form = super::raw::DefinitionForm::Infix;
                    }
                    self.bump();
                    params.push((right, 0));
                }
                op
            }
            (Tok::Word(name), _) => {
                let name = name.clone();
                self.bump();
                if self.eat_op("(") {
                    loop {
                        let parameter_start = self.at;
                        let parameter = self.declared_name()?;
                        if let Some(header) = &mut header {
                            header.params.push((parameter_start..self.at, parameter.1));
                        }
                        params.push(parameter);
                        if !self.eat_op(",") {
                            break;
                        }
                    }
                    self.expect_op(")")?;
                } else if self.eat_op("[") {
                    let binders = self.binders()?;
                    self.expect_op("]")?;
                    function = Some(binders);
                    if let Some(header) = &mut header {
                        header.form = super::raw::DefinitionForm::Function;
                    }
                }
                name
            }
            _ => return Err(self.syntax_here("expected a definition")),
        };
        self.expect_op("==")?;
        let body_start = self.at;
        self.record_header(start, body_start, &header);
        if self.peek().is_some_and(|token| token.is_word("INSTANCE")) {
            self.bump();
            let instance = self.instance_tail(at.clone())?;
            self.record_definition(start, body_start, header);
            return Ok(Def {
                name,
                params,
                body: DefBody::Instance(instance),
                at,
                symbol,
                recursive: false,
                local: false,
            });
        }
        let bullet = self.at;
        let body = self.expr()?;
        if top && params.is_empty() && function.is_none() {
            self.add_items(&name, bullet, &body);
        }
        let body = match function {
            Some(binders) => DefBody::Function(binders, body),
            None => DefBody::Expr(body),
        };
        self.record_definition(start, body_start, header);
        Ok(Def {
            name,
            params,
            body,
            at,
            symbol,
            recursive: false,
            local: false,
        })
    }
}
