pub(super) fn checked_power(base: i64, exponent: i64) -> Option<i64> {
    match u32::try_from(exponent) {
        Ok(exponent) => base.checked_pow(exponent),
        Err(_) => match base {
            0 => Some(0),
            1 => Some(1),
            -1 => Some(if exponent_is_even(exponent) { 1 } else { -1 }),
            _ => None,
        },
    }
}

pub(super) fn exponent_is_even(exponent: i64) -> bool {
    exponent % 2 == 0
}
