use pretty::RcDoc;
use tla_syntax::{Expr, Module, Unit, token::Op};

type Doc = RcDoc<'static, ()>;
fn parens(doc: Doc) -> Doc {
    RcDoc::text("(").append(doc).append(")")
}

// Layout only. Grouping/parentheses never depend on whether a line wraps.
fn expression(expr: &Expr) -> Doc {
    match expr {
        Expr::Binary(op @ (Op::And | Op::Or), left, right) => parens(
            expression(left)
                .append(RcDoc::line())
                .append(op.symbol())
                .append(" ")
                .append(expression(right)),
        )
        .nest(2)
        .group(),
        Expr::If {
            cond,
            then,
            otherwise,
        } => parens(
            RcDoc::text("IF ")
                .append(expression(cond))
                .append(RcDoc::line())
                .append("THEN ")
                .append(expression(then))
                .append(RcDoc::line())
                .append("ELSE ")
                .append(expression(otherwise)),
        )
        .nest(2)
        .group(),
        _ => RcDoc::text(expr.to_string()),
    }
}

pub fn render(module: &Module, width: usize) -> String {
    let mut lines = vec![
        RcDoc::text(format!("---- MODULE {} ----", module.name)),
        RcDoc::text(format!("EXTENDS {}", module.extends.join(", "))),
    ];
    for unit in &module.units {
        lines.push(match unit {
            Unit::Variables(names) => RcDoc::text(format!("VARIABLES {}", names.join(", "))),
            Unit::Def(def) if def.params.is_empty() => RcDoc::text(format!("{} ==", def.name))
                .append(RcDoc::line())
                .append(expression(&def.body))
                .nest(2)
                .group(),
            _ => panic!("document experiment only supports its module wrapper"),
        });
    }
    lines.push(RcDoc::text("===="));
    let mut bytes = Vec::new();
    RcDoc::intersperse(lines, RcDoc::hardline())
        .render(width, &mut bytes)
        .unwrap();
    String::from_utf8(bytes).unwrap()
}
