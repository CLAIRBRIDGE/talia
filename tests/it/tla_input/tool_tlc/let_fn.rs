use super::mutation::assert_each_refused;
use super::*;

const QUANT: &str = "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops";
const CHOOSE: &str = "CHOOSE with a condition that can reach a place where TLC stops";
const ARG: &str = "an argument of a recursive operator that can reach a place where TLC stops";
const WRITE: &str = "a value written to a primed variable before a later condition of the same action, where the value can reach a place where TLC stops";
const GUARD: &str = "a \\/ or \\E in a condition of an action that TLC reads before every primed variable has a value, where a part after the first can reach a place where TLC stops";
const INIT_WRITE: &str = "a value written to a variable in Init before a later condition of Init, where the value can reach a place where TLC stops";

#[test]
fn a_let_function_whose_body_can_stop_is_refused_at_each_check() {
    assert_each_refused(
        "RefuseLetFn",
        &[
            ("AllCase", "17:61", QUANT),
            ("AllDiv", "18:76", QUANT),
            ("AllChoose", "19:72", QUANT),
            ("AllApply", "20:67", QUANT),
            ("ExCase", "21:60", QUANT),
            ("ChooseCase", "22:57", CHOOSE),
            ("ChooseDiv", "23:55", CHOOSE),
            ("ArgRec", "24:83", ARG),
            ("NextWrite", "27:82", WRITE),
            ("NextGuard", "28:82", GUARD),
            ("InitWrite", "29:81", INIT_WRITE),
        ],
    );
}

#[test]
fn a_let_function_read_where_tlc_reads_it_agrees_with_tlc() {
    if !tlc_available("a_let_function_read_where_tlc_reads_it_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "RefuseLetFn",
        "RefuseLetFnArgPlain.cfg",
        &[
            ("ArgPlain", "holds", Some(3)),
            ("deadlock", "holds", Some(3)),
        ],
    );
    assert_equal(
        "RefuseLetFn",
        "RefuseLetFnAllSafe.cfg",
        &[
            ("AllSafe", "violated", None),
            ("deadlock", "holds", Some(3)),
        ],
    );
}

const NO_SHRINK: &str = "a recursive call that does not visibly shrink a parameter (Talia needs p - k, Tail(p), or p \\ {x} with x bound in p or chosen from p by CHOOSE; census OP6, OP8)";

#[test]
fn a_let_function_that_removes_a_chosen_element_gets_the_size_measure() {
    let out = new_folder("recchosen");
    let tla = fixture("recchosen/RecChosen.tla");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    let text = std::fs::read_to_string(out.join("RecChosen.tal")).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    let measures = text
        .lines()
        .filter(|line| line.starts_with("  decreases s") && line.ends_with(".size"))
        .count();
    assert_eq!(measures, 2, "{text}");
    for name in ["sum", "cnt"] {
        let note = format!(
            "the recursion of {name} removes from S an element chosen from it; the import writes \"decreases s"
        );
        assert!(stderr.contains(&note), "{note:?} not in {stderr}");
    }
}

#[test]
fn a_let_function_that_removes_a_chosen_element_agrees_with_tlc() {
    if !tlc_available("a_let_function_that_removes_a_chosen_element_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "recchosen/RecChosen",
        "recchosen/RecChosen.cfg",
        &[
            ("Bounded", "holds", Some(27)),
            ("Small", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn a_removed_element_that_need_not_be_in_the_set_is_refused() {
    assert_each_refused(
        "recchosen/RecChosenRefuse",
        &[
            ("OtherSet", "13:68", NO_SHRINK),
            ("NotChoose", "17:49", NO_SHRINK),
            ("Branch", "22:51", NO_SHRINK),
            ("Braces", "26:26", NO_SHRINK),
        ],
    );
}
