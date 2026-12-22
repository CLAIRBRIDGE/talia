use super::*;
use std::cell::Cell;

thread_local! {
    static VISITS: Cell<usize> = const { Cell::new(0) };
}

pub(super) fn count_visit() {
    VISITS.with(|visits| visits.set(visits.get() + 1));
}

fn expression(kind: ExprKind) -> Expr {
    Expr {
        kind,
        span: Span {
            file: "keys.tal".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 1,
            node: None,
        },
    }
}

#[derive(Default)]
struct CountedWriter {
    text: String,
    bytes: usize,
}

impl std::fmt::Write for CountedWriter {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        self.bytes += text.len();
        self.text.push_str(text);
        Ok(())
    }
}

#[test]
fn option_path_keys_visit_each_node_once_per_pass() {
    for depth in [24, 48, 96] {
        let mut path = expression(ExprKind::Name("binding_7".into()));
        let mut expected = String::from("binding_7");
        for _ in 0..depth {
            path = expression(ExprKind::Index(
                Box::new(expression(ExprKind::Member(Box::new(path), "field".into()))),
                Box::new(expression(ExprKind::Int("0".into()))),
            ));
            expected.push_str(".field[0]");
        }
        let nodes = 1 + 3 * depth;
        VISITS.with(|visits| visits.set(0));
        assert_eq!(stable_option_read(&path), Some(expected.clone()));
        assert_eq!(VISITS.with(Cell::get), 2 * nodes);

        VISITS.with(|visits| visits.set(0));
        let mut writer = CountedWriter::default();
        write_expression_key(&path, &mut writer).unwrap();
        assert_eq!(VISITS.with(Cell::get), nodes);
        assert_eq!(writer.bytes, expected.len());
        assert_eq!(writer.text, expected);
    }
}

#[test]
fn keys_preserve_text_and_stable_read_rules() {
    let name = || expression(ExprKind::Name("binding_7".into()));
    let cases = [
        (name(), "binding_7".to_string(), true),
        (
            expression(ExprKind::Prime("binding_7".into())),
            "binding_7'".into(),
            false,
        ),
        (
            expression(ExprKind::Parenthesized(Box::new(name()))),
            "binding_7".into(),
            true,
        ),
        (
            expression(ExprKind::After(Box::new(name()))),
            "binding_7'".into(),
            false,
        ),
        (
            expression(ExprKind::String("a\n\"b".into())),
            "\"a\\n\\\"b\"".into(),
            true,
        ),
        (
            expression(ExprKind::Unary("!".into(), Box::new(name()))),
            "!binding_7".into(),
            false,
        ),
        (
            expression(ExprKind::Binary(
                "+".into(),
                Box::new(name()),
                Box::new(expression(ExprKind::Int("2".into()))),
            )),
            "(binding_7+2)".into(),
            false,
        ),
        (
            expression(ExprKind::Call(
                Box::new(name()),
                vec![
                    expression(ExprKind::Int("2".into())),
                    expression(ExprKind::Int("3".into())),
                ],
            )),
            "binding_7(2,3)".into(),
            false,
        ),
        (
            expression(ExprKind::Call(Box::new(name()), vec![])),
            "binding_7()".into(),
            false,
        ),
        (expression(ExprKind::Bool(true)), "Bool(true)".into(), true),
    ];
    for (value, expected, stable) in cases {
        assert_eq!(expression_key(&value), expected);
        assert_eq!(stable_option_read(&value), stable.then_some(expected));
    }
    let tuple = expression(ExprKind::Tuple(vec![
        name(),
        expression(ExprKind::Bool(false)),
    ]));
    assert_eq!(
        stable_option_read(&tuple),
        Some(format!("{:?}", tuple.kind))
    );
    let unstable = expression(ExprKind::Member(
        Box::new(expression(ExprKind::Call(Box::new(name()), vec![]))),
        "value".into(),
    ));
    assert!(stable_option_read(&unstable).is_none());
    let other_binding = expression(ExprKind::Name("binding_8".into()));
    assert_ne!(expression_key(&name()), expression_key(&other_binding));
}
