use super::super::tla::{self, Kind as K};

const DEPTH: usize = 3;
const MOST: usize = 160;

pub fn short_text(module: &tla::Module, id: tla::Id) -> String {
    text_in(&module.expressions, &module.symbols, id)
}

pub(super) fn text_in(nodes: &[tla::Node], symbols: &[tla::Symbol], id: tla::Id) -> String {
    let mut out = String::new();
    write(nodes, symbols, id, DEPTH, &mut out);
    if out.len() > MOST {
        let mut cut = MOST;
        while !out.is_char_boundary(cut) {
            cut -= 1;
        }
        out.truncate(cut);
        out.push_str("...");
    }
    out
}

fn write(
    nodes: &[tla::Node],
    symbols: &[tla::Symbol],
    id: tla::Id,
    depth: usize,
    out: &mut String,
) {
    let Some(node) = nodes.get(id.0) else {
        out.push('?');
        return;
    };
    if out.len() > MOST {
        return;
    }
    let name = |symbol: &crate::backend::core::SymbolId| {
        symbols
            .get(symbol.0)
            .map_or("?", |symbol| symbol.generated_name.as_str())
            .to_string()
    };
    let mut kind = node.kind.clone();
    match &kind {
        K::Literal(tla::Literal::Int(value)) => return out.push_str(value),
        K::Literal(tla::Literal::Bool(value)) => {
            return out.push_str(if *value { "TRUE" } else { "FALSE" });
        }
        K::Literal(tla::Literal::String(value)) => {
            let short = value.chars().take(24).collect::<String>();
            return out.push_str(&format!("{short:?}"));
        }
        K::Name(symbol) => return out.push_str(&name(symbol)),
        K::Prime(symbol) => return out.push_str(&format!("{}'", name(symbol))),
        K::Builtin(builtin) => return out.push_str(&format!("{builtin:?}")),
        _ => {}
    }
    let label = match &kind {
        K::Unary(operator, _) => format!("{operator:?}"),
        K::Binary(operator, ..) => format!("{operator:?}"),
        K::Quant { universal, .. } => if *universal { "\\A" } else { "\\E" }.to_string(),
        K::Field(_, field) => format!("Field.{field}"),
        other => {
            let text = format!("{other:?}");
            text.split(|c: char| !c.is_alphanumeric())
                .next()
                .unwrap_or("")
                .to_string()
        }
    };
    out.push_str(&label);
    if depth == 0 {
        out.push_str("(..)");
        return;
    }
    let mut children = vec![];
    super::super::lower::children_of(&mut kind, |child| children.push(*child));
    out.push('(');
    for (index, child) in children.into_iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        write(nodes, symbols, child, depth - 1, out);
    }
    out.push(')');
}
