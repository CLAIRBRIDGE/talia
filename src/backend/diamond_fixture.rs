use crate::backend::core::*;
use std::sync::Arc;

pub(super) fn model() -> Model {
    let checked = crate::check::check(
        crate::parser::parse(
            "diamond.tal",
            "state x: Int\ninit { x = 0 }\nstep { next {} }\n",
        )
        .unwrap(),
    )
    .unwrap();
    crate::backend::resolve::resolve(&checked).unwrap()
}

pub(super) fn push(model: &mut Model, kind: ExprKind, ty: ValueType) -> ExprId {
    let id = ExprId(model.expressions.len());
    model.expressions.push(Expression {
        kind,
        ty,
        effect: Effect::at(Level::Constant),
        origin: model.symbols[0].origin.clone(),
    });
    id
}

pub(super) fn diamond(model: &mut Model, depth: usize, set: bool) -> ExprId {
    let ty = if set {
        ValueType::Set(Arc::new(ValueType::Int))
    } else {
        ValueType::Int
    };
    let kind = if set {
        ExprKind::Builtin(Builtin::SetEmpty, vec![])
    } else {
        ExprKind::Literal(Literal::Int("0".into()))
    };
    let mut body = push(model, kind, ty.clone());
    for level in 0..depth {
        let symbol = SymbolId(model.symbols.len());
        let mut info = model.symbols[0].clone();
        info.source_name = format!("diamond_{set}_{level}");
        info.generated_name = info.source_name.clone();
        info.kind = SymbolKind::Constant;
        info.ty = Some(ty.clone());
        model.symbols.push(info);
        model.definitions.push(Definition {
            symbol,
            kind: DefinitionKind::Value(body),
        });
        let left = push(model, ExprKind::Name(symbol), ty.clone());
        let right = push(model, ExprKind::Name(symbol), ty.clone());
        let kind = if set {
            ExprKind::Builtin(Builtin::SetUnion, vec![left, right])
        } else {
            ExprKind::Binary(Binary::Add, left, right)
        };
        body = push(model, kind, ty.clone());
    }
    body
}
