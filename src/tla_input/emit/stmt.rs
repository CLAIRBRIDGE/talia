use super::super::ast::{Expr, Kind};

#[derive(Clone)]
pub struct Path {
    pub values: Vec<Option<String>>,
    pub order: Vec<usize>,
}

impl Path {
    pub fn new(variables: usize) -> Self {
        Self {
            values: vec![None; variables],
            order: Vec::new(),
        }
    }
    pub fn determined(&self, variable: usize) -> bool {
        self.values[variable].is_some()
    }
    pub fn untouched(&self) -> bool {
        self.values.iter().all(Option::is_none)
    }
    pub fn set(&self, variable: usize, value: String, write: bool) -> Self {
        let mut next = self.clone();
        next.values[variable] = Some(value);
        if write {
            next.order.push(variable);
        }
        next
    }
}

pub enum Stmt {
    Line(String),
    Invoke(String),
    Block(String, Vec<Stmt>),
    When(String, Vec<Stmt>, Vec<Stmt>),
}

pub fn print(stmts: &[Stmt], depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    for stmt in stmts {
        match stmt {
            Stmt::Line(text) | Stmt::Invoke(text) => {
                out.push_str(&pad);
                out.push_str(text);
                out.push('\n');
            }
            Stmt::Block(header, body) => {
                out.push_str(&format!("{pad}{header} {{\n"));
                print(body, depth + 1, out);
                out.push_str(&format!("{pad}}}\n"));
            }
            Stmt::When(condition, then, otherwise) => {
                out.push_str(&format!("{pad}when {condition} {{\n"));
                print(then, depth + 1, out);
                out.push_str(&format!("{pad}}} else {{\n"));
                print(otherwise, depth + 1, out);
                out.push_str(&format!("{pad}}}\n"));
            }
        }
    }
}

pub fn children(e: &Expr) -> Vec<&Expr> {
    let mut items: Vec<&Expr> = Vec::new();
    match &e.kind {
        Kind::Name(_, args) | Kind::Through(_, args) => items.extend(args),
        Kind::Unary(_, a)
        | Kind::Prime(a)
        | Kind::Unchanged(a)
        | Kind::Enabled(a)
        | Kind::Always(a)
        | Kind::Eventually(a)
        | Kind::Lambda(_, a) => items.push(a),
        Kind::Binary(_, a, b) | Kind::FnSet(a, b) | Kind::Action(_, a, b) | Kind::Fair(_, a, b) => {
            items.push(a);
            items.push(b);
        }
        Kind::Junction(_, list) | Kind::SetEnum(list) | Kind::Tuple(list) => items.extend(list),
        Kind::Apply(f, args) => {
            items.push(f);
            items.extend(args);
        }
        Kind::Field(a, _) => items.push(a),
        Kind::SetFilter(binder, p) => {
            items.extend(binder.domain.as_ref());
            items.push(p);
        }
        Kind::SetMap(value, binders) => {
            items.push(value);
            items.extend(binders.iter().filter_map(|binder| binder.domain.as_ref()));
        }
        Kind::FnCons(binders, body) | Kind::Quant(_, binders, body) => {
            items.extend(binders.iter().filter_map(|binder| binder.domain.as_ref()));
            items.push(body);
        }
        Kind::Choose(binder, body) => {
            items.extend(binder.domain.as_ref());
            items.push(body);
        }
        Kind::Record(fields) | Kind::RecordSet(fields) => {
            items.extend(fields.iter().map(|(_, value)| value))
        }
        Kind::Except(f, updates) => {
            items.push(f);
            for (path, value) in updates {
                for step in path {
                    if let super::super::ast::PathStep::Index(args) = step {
                        items.extend(args);
                    }
                }
                items.push(value);
            }
        }
        Kind::If(c, a, b) => items.extend([&**c, &**a, &**b]),
        Kind::Case(arms, other) => {
            for (guard, value) in arms {
                items.push(guard);
                items.push(value);
            }
            items.extend(other.as_deref());
        }
        Kind::Let(defs, body) => {
            for def in defs {
                match &def.body {
                    super::super::ast::DefBody::Expr(value) => items.push(value),
                    super::super::ast::DefBody::Function(binders, value) => {
                        items.extend(binders.iter().filter_map(|binder| binder.domain.as_ref()));
                        items.push(value);
                    }
                    super::super::ast::DefBody::Instance(_) => {}
                }
            }
            items.push(body);
        }
        Kind::Num(_)
        | Kind::Str(_)
        | Kind::Bool(_)
        | Kind::At
        | Kind::Unsupported(_)
        | Kind::OpArg(_) => {}
    }
    items
}
