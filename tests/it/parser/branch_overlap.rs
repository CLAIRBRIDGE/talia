use talia::{check, parser};

fn model(body: &str) -> String {
    format!(
        "state x: 0..3\nstate m: Map(Int, Int)\ninit {{ x = 0\nm = {{0: 0, 1: 0}} }}\n{body}\nstep {{ go }}\nspec main {{ }}\n"
    )
}

fn outcome(body: &str) -> Result<(), String> {
    parser::parse("branch.tal", &model(body))
        .and_then(check::check)
        .map(|_| ())
        .map_err(|error| error.message)
}

fn overlap(body: &str, name: &str) {
    let message = outcome(body).expect_err("the second write must be refused");
    assert!(
        message.starts_with(&format!(
            "overlapping updates to {name}; first write at branch.tal:"
        )),
        "{message}"
    );
}

#[test]
fn plain_next_control() {
    overlap("action go { next { x' = 1\nx' = 2 } }", "x");
}

#[test]
fn two_writes_in_the_then_branch() {
    overlap("action go { next { if x == 0 { x' = 1\nx' = 2 } } }", "x");
}

#[test]
fn unchecked_second_write_in_the_then_branch() {
    overlap("action go { next { if x == 0 { x' = 1\nx' = zzz } } }", "x");
}

#[test]
fn two_writes_in_the_else_branch() {
    overlap(
        "action go { next { if x == 0 { x' = 1 } else { x' = 2\nx' = 3 } } }",
        "x",
    );
}

#[test]
fn two_writes_in_an_else_if_branch() {
    overlap(
        "action go { next { if x == 0 { x' = 1 } else if x == 1 { x' = 2\nx' = 3 } } }",
        "x",
    );
}

#[test]
fn two_writes_of_a_map_key() {
    overlap(
        "action go { next { if x == 0 { m'[0] = 1\nm'[0] = 2 } } }",
        "m",
    );
}

#[test]
fn two_writes_in_an_update_declaration() {
    overlap(
        "update both() { next { if x == 0 { x' = 1\nx' = 2 } } }\naction go { next { both() } }",
        "x",
    );
}

#[test]
fn legal_twins_still_compile() {
    for body in [
        "action go { next { if x == 0 { x' = 1 } else { x' = 2 } } }",
        "action go { next { if x == 0 { x' = 1\nm'[0] = 1 } else if x == 1 { x' = 2 } else { x' = 3 } } }",
        "action go { next { if x == 0 { m'[0] = 1\nm'[1] = 2 } } }",
    ] {
        outcome(body).unwrap_or_else(|message| panic!("{body}: {message}"));
    }
}
