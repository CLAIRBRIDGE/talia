use super::*;

const MB: usize = 1_000_000;

fn terms(r: usize) -> (usize, usize, usize) {
    let estimate = r + r / 10 - MB;
    (estimate, estimate + 32 * MB, r * 87 / 100)
}

fn old_rule_stops(limit: usize, step: usize) -> bool {
    let mut r = step;
    loop {
        let (estimate, current, extra) = terms(r);
        if early_rule(estimate, r, Some(limit), 1) {
            return check_sweep_reserve(current, extra, Some(limit)).is_err();
        }
        r += step;
    }
}

fn new_rule_stops(limit: usize, step: usize) -> Option<bool> {
    let mut r = step;
    let mut before: Option<usize> = None;
    let mut first = true;
    loop {
        let (_, current, extra) = terms(r);
        let total = current + extra;
        let margin = reserve_margin(limit, total, before);
        before = Some(total);
        if reserve_due(current, extra, limit, margin) {
            if first {
                return None;
            }
            return Some(check_sweep_reserve(current, extra, Some(limit)).is_err());
        }
        first = false;
        r += step;
    }
}

#[test]
fn the_old_trigger_met_the_reserve_check_over_the_limit_and_the_new_one_never_does() {
    let step = 3 * MB;
    let limits: Vec<usize> = (280..=720).step_by(10).map(|mb| mb * MB).collect();
    let old: Vec<usize> = limits
        .iter()
        .copied()
        .filter(|&limit| old_rule_stops(limit, step))
        .collect();
    assert!(
        !old.is_empty(),
        "the model must reproduce the stops of the old trigger"
    );
    assert!(
        limits
            .iter()
            .any(|limit| *limit > old[0] && !old.contains(limit)),
        "a larger limit passes where a smaller one stopped: {old:?}"
    );
    for &limit in &limits {
        assert_eq!(
            new_rule_stops(limit, step),
            Some(false),
            "the new trigger met the check over the limit at {} MB",
            limit / MB
        );
    }
}

#[test]
fn the_trigger_waits_for_no_sweep_that_cannot_fit_and_fires_before_the_check_refuses() {
    assert!(reserve_due(500 * MB, 100 * MB, 400 * MB, 10 * MB));
    assert!(check_sweep_reserve(500 * MB, 100 * MB, Some(400 * MB)).is_err());
    assert!(!reserve_due(200 * MB, 100 * MB, 400 * MB, 10 * MB));
    assert!(reserve_due(300 * MB, 95 * MB, 400 * MB, 10 * MB));
    assert!(check_sweep_reserve(300 * MB, 95 * MB, Some(400 * MB)).is_ok());
    assert_eq!(reserve_margin(320 * MB, 100 * MB, Some(99 * MB)), 10 * MB);
    assert_eq!(reserve_margin(320 * MB, 100 * MB, Some(80 * MB)), 40 * MB);
    assert_eq!(reserve_margin(320 * MB, 100 * MB, None), 40 * MB);
}

#[test]
fn a_new_search_reads_no_sweep_total_of_an_earlier_search() {
    let first = Visited::new(1, true);
    assert_eq!(first.sweep_history.swap(100 * MB), None);
    assert_eq!(first.sweep_history.swap(120 * MB), Some(100 * MB));
    let second = Visited::new(1, true);
    assert_eq!(second.sweep_history.swap(50 * MB), None);
    assert_eq!(first.sweep_history.swap(130 * MB), Some(120 * MB));
}
