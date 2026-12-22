use super::*;
use crate::parser;

fn value_mut(declarations: &mut [Decl], name: &str) -> Span {
    declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Const(value, _) if declaration.name == name => Some(value.span.clone()),
            _ => None,
        })
        .expect("constant")
}

fn set_value_span(declarations: &mut [Decl], name: &str, span: Span) {
    for declaration in declarations {
        if declaration.name == name
            && let DeclKind::Const(value, _) = &mut declaration.kind
        {
            value.span = span.clone();
        }
    }
}

const MODEL: &str = "const number = 1\nconst flag = True\nconst other = 2\n\
state x: Bool\ninit { x = flag }\nstep { next { } }\ninvariant small { number < other }\n";

#[test]
fn a_key_with_two_types_stops_the_compiler_and_names_both_nodes() {
    let mut declarations = parser::parse("keys.tal", MODEL).unwrap();
    let number = value_mut(&mut declarations, "number");
    set_value_span(&mut declarations, "flag", number);
    let error = crate::check::check(declarations)
        .err()
        .expect("one key holds Int and Bool");
    assert!(error.message.contains("one type key holds"), "{error}");
    assert!(error.message.contains("Int"), "{error}");
    assert!(error.message.contains("Bool"), "{error}");
    assert!(error.message.contains("`1` in number"), "{error}");
    assert!(error.message.contains("`True` in flag"), "{error}");
}

#[test]
fn a_key_with_one_type_passes() {
    let mut declarations = parser::parse("keys.tal", MODEL).unwrap();
    let number = value_mut(&mut declarations, "number");
    set_value_span(&mut declarations, "other", number);
    crate::check::check(declarations).expect("one key holds one type");
}
