use super::*;

pub(super) fn integer(value: i64) -> String {
    if value < 0 {
        format!("(- {})", value.unsigned_abs())
    } else {
        value.to_string()
    }
}

pub(super) fn smt_power(base: &str, exponent: u64) -> String {
    if exponent == 0 {
        return "1".into();
    }
    let highest = 63 - exponent.leading_zeros() as usize;
    let selected = (0..=highest)
        .filter(|bit| exponent & (1 << bit) != 0)
        .map(|bit| format!("talia_pow_{bit}"))
        .collect::<Vec<_>>();
    let mut body = if selected.len() == 1 {
        selected[0].clone()
    } else {
        format!("(* {})", selected.join(" "))
    };
    for bit in (0..=highest).rev() {
        let value = if bit == 0 {
            base.into()
        } else {
            format!("(* talia_pow_{} talia_pow_{})", bit - 1, bit - 1)
        };
        body = format!("(let ((talia_pow_{bit} {value})) {body})");
    }
    body
}
pub(super) fn outside_tlc_range(term: &str) -> String {
    format!("(or (< {term} -2147483648) (> {term} 2147483647))")
}

pub(super) fn is_atom(term: &str) -> bool {
    !term.contains(['(', ')', ' ', '|', '"'])
}

pub(super) fn and(terms: &[String]) -> String {
    match terms {
        [] => "true".into(),
        [term] => term.clone(),
        _ => format!("(and {})", terms.join(" ")),
    }
}
pub(super) fn or(terms: &[String]) -> String {
    match terms {
        [] => "false".into(),
        [term] => term.clone(),
        _ => format!("(or {})", terms.join(" ")),
    }
}

pub(super) fn located(span: &Span, message: &str) -> String {
    format!(
        "Talia {}:{}:{}: {message}",
        span.file, span.line, span.column
    )
}

pub(super) fn model_error(error: &str) -> Option<(Span, String)> {
    let rest = error.strip_prefix("Talia ")?;
    let (span, index) = rest.match_indices(": ").find_map(|(index, _)| {
        let mut place = rest[..index].rsplitn(3, ':');
        let column = place.next()?.parse().ok()?;
        let line = place.next()?.parse().ok()?;
        let file = place.next()?.to_owned();
        let span = Span {
            file,
            line,
            column,
            start: 0,
            end: 0,
            node: None,
        };
        Some((span, index))
    })?;
    let message = &rest[index + 2..];
    (!message.starts_with("not supported on --engine symbolic yet")).then(|| (span, message.into()))
}

pub(super) fn let_chain(bindings: &[(String, String)], body: &str) -> String {
    let mut text = String::new();
    for (name, value) in bindings {
        text.push_str(&format!("(let (({name} {value})) "));
    }
    text.push_str(body);
    text.extend(std::iter::repeat_n(')', bindings.len()));
    text
}
