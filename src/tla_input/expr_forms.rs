use super::ast::{Binder, Expr, Kind, PathStep, Pattern};
use super::lexer::Tok;
use super::parser::{PResult, Parser};

impl Parser {
    pub(super) fn braces(&mut self, at: super::Place) -> PResult<Expr> {
        self.bump();
        if self.eat_op("}") {
            return Ok(Expr::new(Kind::SetEnum(Vec::new()), at));
        }
        let first = self.expr()?;
        if self.eat_op(":") {
            if let Some(binder) = as_binder(&first) {
                let predicate = self.expr()?;
                self.expect_op("}")?;
                return Ok(Expr::new(
                    Kind::SetFilter(Box::new(binder), Box::new(predicate)),
                    at,
                ));
            }
            let binders = self.binders()?;
            self.expect_op("}")?;
            return Ok(Expr::new(Kind::SetMap(Box::new(first), binders), at));
        }
        let mut items = vec![first];
        while self.eat_op(",") {
            items.push(self.expr()?);
        }
        self.expect_op("}")?;
        Ok(Expr::new(Kind::SetEnum(items), at))
    }

    pub(super) fn brackets(&mut self, at: super::Place) -> PResult<Expr> {
        self.bump();
        let record = self
            .peek_at(0)
            .is_some_and(|token| matches!(token.tok, Tok::Word(_)))
            && self
                .peek_at(1)
                .is_some_and(|token| token.is_op("|->") || token.is_op(":"));
        if record {
            let set = self.peek_at(1).is_some_and(|token| token.is_op(":"));
            let mut fields = Vec::new();
            loop {
                let name = self.word("a field name")?;
                self.expect_op(if set { ":" } else { "|->" })?;
                fields.push((name, self.expr()?));
                if !self.eat_op(",") {
                    break;
                }
            }
            self.expect_op("]")?;
            let kind = if set {
                Kind::RecordSet(fields)
            } else {
                Kind::Record(fields)
            };
            return Ok(Expr::new(kind, at));
        }
        let first = self.expr()?;
        if self.peek().is_some_and(|token| token.is_word("EXCEPT")) {
            self.bump();
            let mut updates = Vec::new();
            loop {
                self.expect_op("!")?;
                let mut path = Vec::new();
                loop {
                    if self.eat_op(".") {
                        path.push(PathStep::Field(self.word("a field name")?));
                    } else if self.eat_op("[") {
                        path.push(PathStep::Index(self.list_until("]")?));
                    } else {
                        break;
                    }
                }
                self.expect_op("=")?;
                updates.push((path, self.expr()?));
                if !self.eat_op(",") {
                    break;
                }
            }
            self.expect_op("]")?;
            return Ok(Expr::new(Kind::Except(Box::new(first), updates), at));
        }
        if self.eat_op("->") {
            let range = self.expr()?;
            self.expect_op("]")?;
            return Ok(Expr::new(Kind::FnSet(Box::new(first), Box::new(range)), at));
        }
        if self.eat_op("]") {
            if self.peek().is_some_and(|token| token.tok == Tok::Sub) {
                self.bump();
                let subscript = self.subscript()?;
                return Ok(Expr::new(
                    Kind::Action(true, Box::new(first), Box::new(subscript)),
                    at,
                ));
            }
            return Err(self.syntax_at(&at, "[A] needs a subscript, as in [A]_vars"));
        }
        let mut binders = Vec::new();
        let mut pending = Vec::new();
        let mut current = first;
        loop {
            match as_binder(&current) {
                Some(mut binder) => {
                    if !pending.is_empty() {
                        let Pattern::Name(last) = &binder.pattern else {
                            return Err(self.syntax_at(&current.at, "unexpected tuple binder"));
                        };
                        let domain = binder.domain.clone();
                        for name in pending.drain(..) {
                            binders.push(Binder {
                                pattern: Pattern::Name(name),
                                domain: domain.clone(),
                                at: current.at.clone(),
                            });
                        }
                        binder.pattern = Pattern::Name(last.clone());
                    }
                    binders.push(binder);
                }
                None => match &current.kind {
                    Kind::Name(name, arguments) if arguments.is_empty() => {
                        pending.push(name.clone())
                    }
                    _ => return Err(self.syntax_at(&current.at, "expected x \\in S in a function")),
                },
            }
            if self.eat_op(",") {
                current = self.expr()?;
                continue;
            }
            break;
        }
        if !pending.is_empty() {
            return Err(self.syntax_at(&at, "a function parameter needs a domain"));
        }
        self.expect_op("|->")?;
        let body = self.expr()?;
        self.expect_op("]")?;
        Ok(Expr::new(Kind::FnCons(binders, Box::new(body)), at))
    }

    pub(super) fn binders(&mut self) -> PResult<Vec<Binder>> {
        let mut binders = Vec::new();
        loop {
            let mut group = Vec::new();
            loop {
                let at = self.place_here();
                if self.eat_op("<<") {
                    let mut names = vec![self.word("a bound name")?];
                    while self.eat_op(",") {
                        names.push(self.word("a bound name")?);
                    }
                    self.expect_op(">>")?;
                    group.push((Pattern::Tuple(names), at));
                } else {
                    group.push((Pattern::Name(self.word("a bound name")?), at));
                }
                if !self.eat_op(",") {
                    break;
                }
            }
            let domain = if self.eat_op("\\in") {
                Some(self.expr()?)
            } else {
                None
            };
            for (pattern, at) in group {
                binders.push(Binder {
                    pattern,
                    domain: domain.clone(),
                    at,
                });
            }
            if domain.is_some() && self.eat_op(",") {
                continue;
            }
            return Ok(binders);
        }
    }
}

fn as_binder(value: &Expr) -> Option<Binder> {
    let Kind::Binary(symbol, left, right) = &value.kind else {
        return None;
    };
    if symbol != "\\in" {
        return None;
    }
    let pattern = match &left.kind {
        Kind::Name(name, arguments) if arguments.is_empty() => Pattern::Name(name.clone()),
        Kind::Tuple(items) => Pattern::Tuple(
            items
                .iter()
                .map(|item| match &item.kind {
                    Kind::Name(name, arguments) if arguments.is_empty() => Some(name.clone()),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?,
        ),
        _ => return None,
    };
    Some(Binder {
        pattern,
        domain: Some((**right).clone()),
        at: value.at.clone(),
    })
}
