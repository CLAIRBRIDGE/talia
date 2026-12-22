use super::{
    compile_nested,
    core::{SymbolId, ValueType},
    lower,
    tla::*,
};
use crate::{
    artifact::{Build, Job, diagnostic_text, quote},
    ast, plan,
};
use pretty::RcDoc;
type Doc = RcDoc<'static, ()>;
fn text(s: impl Into<String>) -> Doc {
    RcDoc::text(s.into())
}
fn parens(d: Doc) -> Doc {
    text("(").append(d).append(")")
}

fn concatenate_balanced(mut documents: Vec<Doc>) -> Doc {
    if documents.is_empty() {
        return RcDoc::nil();
    }
    while documents.len() > 1 {
        let mut combined = Vec::with_capacity(documents.len().div_ceil(2));
        let mut pairs = documents.into_iter();
        while let Some(left) = pairs.next() {
            combined.push(match pairs.next() {
                Some(right) => left.append(right),
                None => left,
            });
        }
        documents = combined;
    }
    documents.pop().unwrap()
}

fn intersperse_balanced(documents: impl IntoIterator<Item = Doc>, separator: Doc) -> Doc {
    let mut parts = Vec::new();
    for document in documents {
        if !parts.is_empty() {
            parts.push(separator.clone());
        }
        parts.push(document);
    }
    concatenate_balanced(parts)
}

struct Printer<'a> {
    module: &'a Module,
    recursive: std::cell::Cell<Option<(SymbolId, SymbolId)>>,
}

mod module;
pub use module::render;
pub(crate) use module::render_nested;
mod annotations;
mod expressions;
mod name_order;
mod nested_asserts;
mod ranges;
