pub(super) fn parse_integer(value: &str) -> Result<i64, String> {
    smt_decimal(value)?
        .parse()
        .map_err(|_| format!("invalid integer in Z3 model: {value}"))
}

pub(super) fn decimal(value: &str) -> Result<String, String> {
    let value = value.trim();
    let (negative, digits) = value
        .strip_prefix('-')
        .map_or((false, value), |digits| (true, digits));
    if digits.is_empty() || !digits.chars().all(|character| character.is_ascii_digit()) {
        return Err(format!("invalid integer: {value}"));
    }
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() {
        return Ok("0".into());
    }
    Ok(if negative {
        format!("-{digits}")
    } else {
        digits.into()
    })
}

pub(super) fn smt_decimal(value: &str) -> Result<String, String> {
    let value = value.trim();
    if let Some(value) = value
        .strip_prefix("(- ")
        .and_then(|value| value.strip_suffix(')'))
    {
        return decimal(&format!("-{value}"));
    }
    decimal(value)
}

pub(super) fn decimal_to_smt(value: &str) -> String {
    value
        .strip_prefix('-')
        .map_or_else(|| value.into(), |value| format!("(- {value})"))
}

pub(super) fn negate_decimal(value: &str) -> String {
    if value == "0" {
        "0".into()
    } else if let Some(value) = value.strip_prefix('-') {
        value.into()
    } else {
        format!("-{value}")
    }
}

pub(super) fn outside_tlc_decimal(value: &str) -> bool {
    let (negative, digits) = value
        .strip_prefix('-')
        .map_or((false, value), |digits| (true, digits));
    let limit = if negative { "2147483648" } else { "2147483647" };
    digits.len() > limit.len() || (digits.len() == limit.len() && digits > limit)
}
