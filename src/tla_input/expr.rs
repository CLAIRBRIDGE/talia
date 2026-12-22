#[path = "expr/let_in.rs"]
mod let_in;

use super::ast::{Expr, Kind};
use super::lexer::Tok;
use super::ops;
use super::parser::{PResult, Parser};

pub(super) const MAX_EXPRESSION_DEPTH: usize = 1000;

impl Parser {
    pub fn expr(&mut self) -> PResult<Expr> {
        self.expr_from(0)
    }

    pub(super) fn expr_from(&mut self, min: u8) -> PResult<Expr> {
        let mut left = self.prefix_expr()?;
        let mut last: Option<(String, ops::Infix)> = None;
        let mut product = false;
        loop {
            if self.retained.is_some() && (self.retained_proof_start() || self.dotted_minus()) {
                break;
            }
            let Some(token) = self.peek() else { break };
            let Tok::Op(symbol) = &token.tok else { break };
            let symbol = symbol.clone();
            let Some(info) = ops::infix(&symbol) else {
                break;
            };
            if info.low < min {
                break;
            }
            if let Some((previous, before)) = &last {
                let overlap = info.low <= before.high && before.low <= info.high;
                let same = ops::synonym(previous) == ops::synonym(&symbol);
                if overlap && !(same && info.left) {
                    return Err(self.syntax_here(&format!(
                        "{previous} and {symbol} need parentheses (their precedences overlap)"
                    )));
                }
            }
            let at = self.place_here();
            self.bump();
            if info.high >= 12
                && matches!(self.peek().map(|token| &token.tok), Some(Tok::Op(next)) if next == "-")
            {
                return Err(self.syntax_here(&format!(
                    "{symbol} and - need parentheses (their precedences overlap)"
                )));
            }
            let right = self.expr_from(info.high + 1)?;
            left = match symbol.as_str() {
                "/\\" | "\\/" if self.scope_mode => Expr::new(
                    Kind::Binary(symbol.clone(), Box::new(left), Box::new(right)),
                    at,
                ),
                "/\\" | "\\/" => {
                    let and = symbol == "/\\";
                    match left.kind {
                        Kind::Junction(kind, mut items)
                            if kind == and && last.is_some() && left.casts.is_empty() =>
                        {
                            items.push(right);
                            Expr::new(Kind::Junction(and, items), left.at)
                        }
                        _ => {
                            let first = left.at.clone();
                            Expr::new(Kind::Junction(and, vec![left, right]), first)
                        }
                    }
                }
                "\\X" if product => match left.kind {
                    Kind::Name(name, mut items) => {
                        items.push(right);
                        Expr::new(Kind::Name(name, items), left.at)
                    }
                    _ => unreachable!("a product chain is a name node"),
                },
                "\\X" => {
                    product = true;
                    let first = left.at.clone();
                    Expr::new(Kind::Name("\\X".into(), vec![left, right]), first)
                }
                _ if !ops::standard_infix(&symbol) => {
                    Expr::new(Kind::Name(symbol.clone(), vec![left, right]), at)
                }
                _ => Expr::new(
                    Kind::Binary(symbol.clone(), Box::new(left), Box::new(right)),
                    at,
                ),
            };
            last = Some((symbol, info));
        }
        Ok(left)
    }

    fn prefix_operand(&mut self, symbol: &str, (low, high): (u8, u8)) -> PResult<Expr> {
        let operand = self.expr_from(high + 1)?;
        if let Some(Tok::Op(next)) = self.peek().map(|token| &token.tok)
            && let Some(info) = ops::infix(next)
            && info.low <= high
            && low <= info.high
            && !(self.retained.is_some() && (self.retained_proof_start() || self.dotted_minus()))
        {
            let next = next.clone();
            return Err(self.syntax_here(&format!(
                "{symbol} and {next} need parentheses (their precedences overlap)"
            )));
        }
        Ok(operand)
    }

    fn prefix_expr(&mut self) -> PResult<Expr> {
        if self.depth > MAX_EXPRESSION_DEPTH {
            return Err(self.syntax_here(&format!(
                "the expression nests deeper than {MAX_EXPRESSION_DEPTH} levels"
            )));
        }
        self.depth += 1;
        let parsed = self.enclosed_prefix_expr();
        self.depth -= 1;
        parsed
    }

    fn enclosed_prefix_expr(&mut self) -> PResult<Expr> {
        if let Some(arg) = self.scope_operator_argument() {
            return Ok(arg);
        }
        let token = self.need("an expression")?;
        let at = self.place_here();
        if matches!(token.tok, Tok::BlockComment(_)) {
            let value = self.cast_value()?;
            return self.postfix(value);
        }
        if let Tok::Op(symbol) = &token.tok {
            let symbol = symbol.clone();
            if symbol == "/\\" || symbol == "\\/" {
                return self.junction(symbol == "/\\");
            }
            if let Some(range) = ops::prefix(&symbol) {
                self.bump();
                let operand = Box::new(self.prefix_operand(&symbol, range)?);
                let kind = match symbol.as_str() {
                    "[]" => Kind::Always(operand),
                    "<>" => Kind::Eventually(operand),
                    _ => Kind::Unary(symbol, operand),
                };
                return Ok(Expr::new(kind, at));
            }
        }
        if let Tok::Word(word) = &token.tok
            && let Some(range) = ops::prefix(word)
        {
            let word = word.clone();
            self.bump();
            let operand = Box::new(self.prefix_operand(&word, range)?);
            let kind = match word.as_str() {
                "UNCHANGED" => Kind::Unchanged(operand),
                "ENABLED" => Kind::Enabled(operand),
                _ => Kind::Unary(word, operand),
            };
            return Ok(Expr::new(kind, at));
        }
        let primary = self.primary()?;
        self.postfix(primary)
    }

    fn junction(&mut self, and: bool) -> PResult<Expr> {
        let bullet = if and { "/\\" } else { "\\/" };
        let column = self.peek().map(|token| token.col).unwrap_or(0);
        let at = self.place_here();
        let mut items = Vec::new();
        loop {
            self.bump();
            self.fences.push(column);
            let item = self.expr();
            self.fences.pop();
            items.push(item?);
            match self.peek() {
                Some(token) if token.col == column && token.is_op(bullet) => continue,
                _ => break,
            }
        }
        Ok(Expr::new(Kind::Junction(and, items), at))
    }

    fn postfix(&mut self, mut value: Expr) -> PResult<Expr> {
        while let Some(token) = self.peek() {
            if token.is_op("'") {
                let at = value.at.clone();
                self.bump();
                value = Expr::new(Kind::Prime(Box::new(value)), at);
            } else if token.is_op("[") && self.adjacent() {
                let at = value.at.clone();
                self.bump();
                let arguments = self.list_until("]")?;
                value = Expr::new(Kind::Apply(Box::new(value), arguments), at);
            } else if token.is_op(".") {
                let at = value.at.clone();
                self.bump();
                let field = self.word("a field name")?;
                value = Expr::new(Kind::Field(Box::new(value), field), at);
            } else if token.is_op("^+") || token.is_op("^*") || token.is_op("^#") {
                let at = self.place_here();
                let Tok::Op(symbol) = token.tok.clone() else {
                    unreachable!()
                };
                self.bump();
                value = if self.scope_mode {
                    Expr::new(Kind::Name(symbol, vec![value]), at)
                } else {
                    Expr::new(
                        Kind::Unsupported("a closure operator ^+, ^* or ^#".into()),
                        at,
                    )
                };
            } else {
                break;
            }
        }
        Ok(value)
    }

    pub(super) fn list_until(&mut self, close: &str) -> PResult<Vec<Expr>> {
        let mut items = Vec::new();
        if self.eat_op(close) {
            return Ok(items);
        }
        loop {
            items.push(self.expr()?);
            if self.eat_op(",") {
                continue;
            }
            self.expect_op(close)?;
            return Ok(items);
        }
    }

    pub(super) fn primary(&mut self) -> PResult<Expr> {
        let token = self.need("an expression")?;
        let at = self.place_here();
        match token.tok {
            Tok::Number(value) => {
                self.bump();
                Ok(Expr::new(Kind::Num(value), at))
            }
            Tok::Str(value) => {
                self.bump();
                Ok(Expr::new(Kind::Str(value), at))
            }
            Tok::Fair(strong) => {
                self.bump();
                let subscript = self.subscript()?;
                self.expect_op("(")?;
                let action = self.expr()?;
                self.expect_op(")")?;
                Ok(Expr::new(
                    Kind::Fair(strong, Box::new(subscript), Box::new(action)),
                    at,
                ))
            }
            Tok::Op(symbol) => self.bracketed(&symbol, at),
            Tok::Word(word) => self.word_primary(&word, at),
            _ => Err(self.syntax_here("expected an expression")),
        }
    }

    fn word_primary(&mut self, word: &str, at: super::Place) -> PResult<Expr> {
        self.bump();
        match word {
            "TRUE" => Ok(Expr::new(Kind::Bool(true), at)),
            "FALSE" => Ok(Expr::new(Kind::Bool(false), at)),
            "IF" => {
                let condition = self.expr()?;
                self.expect_word("THEN")?;
                let then = self.expr()?;
                self.expect_word("ELSE")?;
                let otherwise = self.expr()?;
                Ok(Expr::new(
                    Kind::If(Box::new(condition), Box::new(then), Box::new(otherwise)),
                    at,
                ))
            }
            "CASE" => {
                let mut arms = Vec::new();
                let mut other = None;
                loop {
                    if self.peek().is_some_and(|token| token.is_word("OTHER")) {
                        self.bump();
                        self.expect_op("->")?;
                        other = Some(Box::new(self.expr()?));
                        break;
                    }
                    let guard = self.expr()?;
                    self.expect_op("->")?;
                    let value = self.expr()?;
                    arms.push((guard, value));
                    if !self.eat_op("[]") {
                        break;
                    }
                }
                Ok(Expr::new(Kind::Case(arms, other), at))
            }
            "LET" => self.let_expression(at),
            "CHOOSE" => {
                let mut binders = self.binders()?;
                self.expect_op(":")?;
                let body = self.expr()?;
                if binders.len() != 1 {
                    return Ok(Expr::new(
                        Kind::Unsupported("CHOOSE with several binders".into()),
                        at,
                    ));
                }
                Ok(Expr::new(
                    Kind::Choose(Box::new(binders.remove(0)), Box::new(body)),
                    at,
                ))
            }
            "LAMBDA" => {
                let mut names = vec![self.word("a parameter")?];
                while self.eat_op(",") {
                    names.push(self.word("a parameter")?);
                }
                self.expect_op(":")?;
                let body = self.expr()?;
                Ok(Expr::new(Kind::Lambda(names, Box::new(body)), at))
            }
            _ if ops::RESERVED.contains(&word) && word != "BOOLEAN" => {
                Err(self.syntax_at(&at, &format!("unexpected {word}")))
            }
            _ => {
                if self.eat_op("::") {
                    return self.expr();
                }
                let arguments = if self.peek().is_some_and(|token| token.is_op("(")) {
                    self.bump();
                    self.list_until(")")?
                } else {
                    Vec::new()
                };
                if self.retained.is_some() && self.eat_op("::") {
                    return self.expr();
                }
                if self.eat_op("!") {
                    if self.retained.is_some() {
                        return self.retained_selector(at);
                    }
                    let mut path = vec![word.to_string()];
                    let mut last;
                    let mut middle = Vec::new();
                    loop {
                        match self.peek().map(|token| token.tok.clone()) {
                            Some(Tok::Word(name)) => {
                                self.bump();
                                path.push(name);
                            }
                            Some(Tok::Number(position))
                                if path.len() == 1 && arguments.is_empty() =>
                            {
                                self.bump();
                                let name = format!("{word}!{position}");
                                return Ok(Expr::new(Kind::Name(name, Vec::new()), at));
                            }
                            Some(Tok::Op(colon))
                                if colon == ":" && path.len() == 1 && arguments.is_empty() =>
                            {
                                self.bump();
                                let name = format!("{word}!:");
                                return Ok(Expr::new(Kind::Name(name, Vec::new()), at));
                            }
                            Some(Tok::Op(_)) | Some(Tok::Number(_)) => {
                                self.bump();
                                return Ok(Expr::new(Kind::Unsupported("a subexpression reference M!1 or M!: (census X:subexpr-ref)".into()), at));
                            }
                            _ => return Err(self.syntax_here("expected a name after !")),
                        }
                        last = if self.peek().is_some_and(|token| token.is_op("(")) {
                            self.bump();
                            self.list_until(")")?
                        } else {
                            Vec::new()
                        };
                        if !self.eat_op("!") {
                            break;
                        }
                        super::inst_param::mark_segment(
                            &mut path,
                            &mut middle,
                            std::mem::take(&mut last),
                        );
                    }
                    if path.len() == 2 && arguments.is_empty() {
                        return Ok(Expr::new(Kind::Name(path.join("!"), last), at));
                    }
                    super::inst_param::mark_segment(&mut path, &mut middle, last);
                    let kept = arguments.into_iter().chain(middle).collect();
                    return Ok(Expr::new(Kind::Through(path, kept), at));
                }
                Ok(Expr::new(Kind::Name(word.to_string(), arguments), at))
            }
        }
    }

    fn bracketed(&mut self, symbol: &str, at: super::Place) -> PResult<Expr> {
        match symbol {
            "(" => {
                self.bump();
                self.fences.push(0);
                let inner = self.expr();
                self.fences.pop();
                let inner = inner?;
                self.expect_op(")")?;
                Ok(inner)
            }
            "@" => {
                self.bump();
                Ok(Expr::new(Kind::At, at))
            }
            "<<" => {
                self.bump();
                let items = self.list_until(">>")?;
                let tuple = Expr::new(Kind::Tuple(items), at.clone());
                if self.peek().is_some_and(|token| token.tok == Tok::Sub) {
                    self.bump();
                    let subscript = self.subscript()?;
                    let action = match tuple.kind {
                        Kind::Tuple(mut items) if items.len() == 1 => items.remove(0),
                        _ => return Err(self.syntax_at(&at, "<<A>>_v needs one action")),
                    };
                    return Ok(Expr::new(
                        Kind::Action(false, Box::new(action), Box::new(subscript)),
                        at,
                    ));
                }
                Ok(tuple)
            }
            "{" => self.braces(at),
            "[" => self.brackets(at),
            "\\A" | "\\E" => {
                self.bump();
                let binders = self.binders()?;
                self.expect_op(":")?;
                let body = self.expr()?;
                Ok(Expr::new(
                    Kind::Quant(symbol == "\\A", binders, Box::new(body)),
                    at,
                ))
            }
            "\\AA" | "\\EE" => {
                self.bump();
                self.binders()?;
                self.expect_op(":")?;
                self.expr()?;
                Ok(Expr::new(
                    Kind::Unsupported("temporal \\AA or \\EE (hiding, census TMP13)".into()),
                    at,
                ))
            }
            _ if ops::infix(symbol).is_some()
                && self
                    .peek_at(1)
                    .is_some_and(|next| next.is_op(",") || next.is_op(")")) =>
            {
                self.bump();
                Ok(Expr::new(Kind::OpArg(symbol.to_string()), at))
            }
            _ => Err(self.syntax_at(&at, &format!("unexpected {symbol}"))),
        }
    }

    pub(super) fn subscript(&mut self) -> PResult<Expr> {
        if self
            .peek()
            .is_some_and(|token| matches!(token.tok, Tok::BlockComment(_)))
        {
            let value = self.cast_value()?;
            return Err(super::annot::error(
                &value.casts[0].at,
                "a cast has no effect here",
            ));
        }
        let at = self.place_here();
        if self.eat_op("<<") {
            let items = self.list_until(">>")?;
            return Ok(Expr::new(Kind::Tuple(items), at));
        }
        let mut name = self.word("a subscript")?;
        while self.adjacent() && self.peek().is_some_and(|token| token.is_op("!")) {
            self.bump();
            name = format!("{name}!{}", self.word("a name after !")?);
        }
        Ok(Expr::new(Kind::Name(name, Vec::new()), at))
    }
}
