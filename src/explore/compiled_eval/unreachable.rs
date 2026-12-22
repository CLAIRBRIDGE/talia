use super::*;

pub(super) fn build<'a>(builder: &Builder<'_, 'a>, id: ExprId) -> Option<Node<'a>> {
    let expression = builder.explorer.model.expression(id);
    let ExprKind::Unreachable(text) = &expression.kind else {
        return None;
    };
    let error = RuntimeError {
        stop: None,
        message: format!("reached unreachable: {text}"),
        source: expression.origin.clone(),
    };
    Some(calls::typed(
        &expression.ty,
        Arc::new(move |_, _, _, _| Err(error.clone())),
    ))
}
