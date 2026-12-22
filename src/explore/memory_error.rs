use super::super::*;

pub(in crate::explore) fn engine_error<'a>(
    explorer: &Explorer<'a>,
    message: String,
) -> RuntimeError {
    if crate::explore::id_limit::is_limit_error(&message) {
        return RuntimeError {
            stop: None,
            message,
            source: Span {
                file: String::new(),
                line: 0,
                column: 0,
                start: 0,
                end: 0,
                node: None,
            },
        };
    }
    let source = explorer
        .model
        .symbols
        .iter()
        .find(|symbol| symbol.source_name == "init")
        .map(|symbol| symbol.origin.clone())
        .unwrap_or_else(|| Span {
            file: "<native>".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 0,
            node: None,
        });
    RuntimeError {
        stop: None,
        message,
        source,
    }
}
