use super::*;

#[test]
fn a_canceled_push_needs_an_expired_budget_or_a_known_stop() {
    let error = "Z3 error: (error \"line 1 column 258370: push canceled\")";
    let push = |elapsed, cause| finish_command("push", Err(error.into()), elapsed, 1, cause, 96);
    assert_eq!(push(Duration::ZERO, None).unwrap_err(), error);
    assert_eq!(
        push(Duration::from_millis(1), None).unwrap_err(),
        "Z3 timeout after 1 ms"
    );
    assert_eq!(
        push(Duration::ZERO, Some(StopCause::RunDeadline)).unwrap_err(),
        stop::RUN_TIMEOUT
    );
    assert_eq!(
        push(Duration::ZERO, Some(StopCause::Memory)).unwrap_err(),
        "Z3 exceeded its memory limit of 96 MB"
    );
    assert_eq!(
        push(Duration::ZERO, Some(StopCause::Interrupt)).unwrap_err(),
        super::super::interrupted_error()
    );
}

#[test]
fn a_late_ordinary_error_keeps_its_text() {
    for text in [
        "invalid push command, numeral expected",
        "line 1 column 8: Resource limits hit in push",
        "line 1 column 8: pop canceled",
    ] {
        let error = format!("Z3 error: (error \"{text}\")");
        for name in ["push", "check-sat"] {
            let result = finish_command(
                name,
                Err(error.clone()),
                Duration::from_millis(2),
                1,
                None,
                96,
            );
            assert_eq!(result.unwrap_err(), error);
        }
    }
}

#[test]
fn a_late_unknown_uses_the_solver_reason() {
    use super::super::{Sat, UnknownReason, session::check_sat_result};

    let check = |reason: &str| {
        let result = finish_command(
            "check-sat",
            Ok("unknown".into()),
            Duration::from_millis(2),
            1,
            None,
            96,
        );
        check_sat_result(result, true, || Ok(reason.into())).unwrap()
    };
    let reason = "(:reason-unknown \"(incomplete quantifiers)\")";
    assert_eq!(
        check(reason),
        Sat::Unknown(UnknownReason::Other(reason.into()))
    );
    for reason in [
        "(:reason-unknown \"timeout\")",
        "(:reason-unknown \"canceled\")",
    ] {
        assert_eq!(check(reason), Sat::Unknown(UnknownReason::Timeout));
    }
}
