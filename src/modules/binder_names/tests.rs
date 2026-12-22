use super::*;

fn renamed(text: &str) -> String {
    let mut declarations = parser::parse("cell.tal", text).unwrap();
    rename_template_binders(&mut declarations).unwrap();
    let mut names = Vec::new();
    for declaration in &declarations {
        let debug = format!("{:?}", declaration.kind);
        let mut rest = debug.as_str();
        while let Some(at) = rest.find("$local_") {
            let end = rest[at..].find('"').map_or(rest.len(), |end| at + end);
            names.push(format!("{}:{}", declaration.name, &rest[at..end]));
            rest = &rest[end..];
        }
    }
    names.join(" ")
}

fn refused(text: &str) -> String {
    let mut declarations = parser::parse("cell.tal", text).unwrap();
    let error = rename_template_binders(&mut declarations).unwrap_err();
    format!(
        "{}:{}: {}",
        error.span.line, error.span.column, error.message
    )
}

const CELL: &str = "state n: Int

init { n = 0 }

action inc { next { n' = n + 1 } }

action add(k: Int) { next { n' = n + k } }
";

#[test]
fn a_binder_with_the_name_of_a_declaration_gets_a_local_name() {
    let text = format!(
        "{CELL}temporal t {{ always {{ eventually {{ any n in 0..0 {{ n' == n }} }} }} }}\n"
    );
    assert_eq!(renamed(&text), "t:$local_n t:$local_n");
    let text = format!("{CELL}invariant q {{ all w in 0..0 {{ n == w }} }}\n");
    assert_eq!(renamed(&text), "");
}

#[test]
fn a_name_that_the_checker_reads_from_the_declaration_keeps_its_name() {
    let text = format!(
        "{CELL}action line {{\n  choose inc in 1..1 {{ inc }}\n}}\n\ninvariant e {{ all inc in 0..0 {{ enabled inc || n > inc }} }}\n"
    );
    assert_eq!(renamed(&text), "line:$local_inc e:$local_inc e:$local_inc");
    let text = format!("{CELL}action set(n: Int) {{ next {{ n' = n }} }}\n");
    assert_eq!(renamed(&text), "set:$local_n set:$local_n");
    let text = format!(
        "{CELL}action line {{\n  choose add in 1..1 {{ add(add) }}\n}}\n\ninvariant e {{ all add in 0..0 {{ enabled add(add) }} }}\n"
    );
    assert_eq!(
        renamed(&text),
        "line:$local_add line:$local_add e:$local_add e:$local_add"
    );
}

#[test]
fn a_call_of_an_action_under_a_binder_of_its_name_is_the_error_of_the_module_alone() {
    let value =
        "actions cannot be used as values; use the action in step, or test it in a step invariant";
    let text = format!("{CELL}invariant s {{ all add in 0..0 {{ add(add) || True }} }}\n");
    assert_eq!(refused(&text), format!("8:33: {value}"));
    let text = format!("{CELL}invariant s {{\n  let add = 1\n  !add(add)\n}}\n");
    assert_eq!(refused(&text), format!("10:4: {value}"));
    for step in ["n' == 1", "inc"] {
        let text = format!("{CELL}invariant s {{ all add in 0..0 {{ add(add) || {step} }} }}\n");
        assert_eq!(refused(&text), "8:33: expected a function value");
    }
    let text = format!(
        "{CELL}temporal t {{ always {{ eventually {{ any add in 0..0 {{ add(add) }} }} }} }}\n"
    );
    assert_eq!(
        refused(&text),
        format!("8:54: {}", crate::check::TEMPORAL_STEP_PLACEMENT)
    );
    let text = format!("{CELL}invariant s {{ all w in 0..0 {{ add(w) || True }} }}\n");
    assert_eq!(renamed(&text), "");
}

#[test]
fn a_primed_let_is_the_error_of_the_module_alone() {
    let text = format!(
        "{CELL}invariant q {{\n  all w in 0..0 {{\n    let n = n + w\n    n' == n\n  }}\n}}\n"
    );
    assert_eq!(
        refused(&text),
        "11:5: n is a let value, fixed when it is computed; for the next value write n' + w, or declare derived n"
    );
    let text = format!("{CELL}action a {{\n  let n = 1\n  next {{ n' = n' + n }}\n}}\n");
    assert_eq!(
        refused(&text),
        "10:15: n is a let value, fixed when it is computed; for the next value write 1, or declare derived n"
    );
}

#[test]
fn a_constructor_call_with_plain_names_gets_its_field_names() {
    let text = format!(
        "{CELL}state m: Int\n\ntype P {{\n  Pair(n: Int, m: Int)\n}}\n\ntype One {{\n  Wrap(v: Int)\n}}\n\ninvariant p {{ all n in 0..0 {{ Pair(n, m) == Pair(n: 0, m: m) && Wrap(n) == Wrap(v: 0) }} }}\n"
    );
    let mut declarations = parser::parse("cell.tal", &text).unwrap();
    rename_template_binders(&mut declarations).unwrap();
    let property = declarations
        .iter()
        .find(|declaration| declaration.name == "p")
        .unwrap();
    let DeclKind::Property(_, body) = &property.kind else {
        unreachable!()
    };
    let ExprKind::Quant { value, .. } = &body.value.kind else {
        unreachable!()
    };
    assert_eq!(
        crate::structure::expression_text(&value.value),
        "Pair(n: $local_n, m) == Pair(n: 0, m) && Wrap($local_n) == Wrap(v: 0)"
    );
}
