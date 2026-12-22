use super::tests::{conv, read, run};

const DIJ: &str = r#"CONSTANTS Proc, defaultInitValue, p1, p2
MCProc == {p1, p2}
VARIABLES temp
Init == temp = [self \in Proc |-> defaultInitValue]
Li4a(self) == temp' = [temp EXCEPT ![self] = Proc \ {self}]
Li4b(self) == /\ temp[self] # {}
              /\ \E j \in temp[self] :
                   temp' = [temp EXCEPT ![self] = temp[self] \ {j}]
Next == \E self \in Proc : Li4a(self) \/ Li4b(self)"#;

const SUBST: &str = "CONSTANTS\n  p1 = p1\n  p2 = p2\n  Proc <- MCProc\n  defaultInitValue = defaultInitValue\nINIT Init\nNEXT Next\n";
const TEMP: &str = "type Temp = Unset as defaultInitValue | One(Proc) | Many(Set(Proc)) by kind\ntemp: Map(Proc, Temp)\n";

#[test]
fn a_set_read_of_a_sum_takes_the_payload_of_its_one_constructor() {
    let solved = run("DijD", DIJ, SUBST, TEMP).unwrap_or_else(|refusal| panic!("{refusal}"));
    assert_eq!(solved.types["var temp"], "Map(Proc, Temp)");
    assert_eq!(solved.types["def MCProc"], "Set(Proc)");
    let left = "temp[self] \\ {j}";
    assert_eq!(
        read(&solved, DIJ, left, "apply").as_deref(),
        Some("chk Temp.Many(.)")
    );
    assert_eq!(
        read(&solved, DIJ, "\\E j \\in temp[self]", "apply").as_deref(),
        Some("chk Temp.Many(.)")
    );
    assert_eq!(
        conv(&solved, DIJ, left, "\\").as_deref(),
        Some("Temp.Many(.)")
    );
    assert_eq!(conv(&solved, DIJ, left, "apply"), None);
    assert_eq!(
        conv(&solved, DIJ, "|-> defaultInitValue]", "defaultInitValue").as_deref(),
        Some("Temp.Unset")
    );
}

#[test]
fn a_checked_read_where_tlc_is_lazy_is_refused() {
    for (name, body) in [
        ("LazyCup", "\\A p \\in Proc : p \\in ({p} \\cup temp[p])"),
        ("LazyCap", "\\A p \\in Proc : p \\in (temp[p] \\cap {p})"),
        ("LazyRight", "\\A p \\in Proc : p \\notin ({p} \\ temp[p])"),
    ] {
        let tla = format!("{DIJ}\nInv == {body}");
        let cfg = format!("{SUBST}INVARIANT Inv\n");
        let refusal = run(name, &tla, &cfg, TEMP).expect_err(name);
        assert!(
            refusal.contains(&format!("{name}.tla:{}:", 11))
                && refusal.contains("where TLC evaluates the set lazily and may not stop"),
            "{name}: {refusal}"
        );
    }
}

#[test]
fn a_conversion_after_a_checked_read_is_refused() {
    let tla = DIJ
        .replace("VARIABLES temp", "VARIABLES temp, s")
        .replace("Init == temp =", "Init == s = {} /\\ temp =")
        .replace(
            "temp' = [temp EXCEPT ![self] = Proc \\ {self}]",
            "temp' = [temp EXCEPT ![self] = Proc \\ {self}] /\\ s' = s",
        )
        .replace(
            "temp' = [temp EXCEPT ![self] = temp[self] \\ {j}]",
            "temp' = temp /\\ s' = temp[self] \\ {j}",
        );
    let types = format!("{TEMP}s: Set(Temp)\n");
    let refusal = run("AfterRead", &tla, SUBST, &types).expect_err("after a read");
    assert!(
        refusal.contains("whose read part needs a conversion"),
        "{refusal}"
    );
}

#[test]
fn a_substitution_that_is_not_a_set_of_model_values_is_refused_as_a_type() {
    let cases = [
        (
            "SubstOther",
            DIJ,
            SUBST.replace("p2 = p2", "p2 = p1"),
            "which the cfg does not bind to the model value p2",
        ),
        (
            "SubstInts",
            &*DIJ.replace("MCProc == {p1, p2}", "MCProc == {1, 2}"),
            SUBST.to_string(),
            "holds a value that is not a constant",
        ),
        (
            "SubstUnion",
            &*DIJ.replace("MCProc == {p1, p2}", "MCProc == {p1} \\cup {p2}"),
            SUBST.to_string(),
            "is not a set literal",
        ),
        (
            "SubstAtom",
            &*DIJ.replace("MCProc == {p1, p2}", "MCProc == {p1, defaultInitValue}"),
            SUBST.to_string(),
            "the value of a `none` or of a fieldless constructor",
        ),
    ];
    for (name, tla, cfg, text) in cases {
        let refusal = run(name, tla, &cfg, TEMP).expect_err(name);
        assert!(
            refusal.starts_with(&format!("{name}.types:1:")) && refusal.contains(text),
            "{name}: {refusal}"
        );
    }
}

#[test]
fn a_fieldless_constructor_whose_value_is_in_a_set_is_refused() {
    let tla = "CONSTANTS Proc, d\nVARIABLE t\nInit == t = d\nNext == UNCHANGED t";
    let cfg = "CONSTANTS\n  Proc = {p1, d}\n  d = d\nINIT Init\nNEXT Next\n";
    let types = "type T = Unset as d | One(Proc) by kind\nt: T\n";
    let refusal = run("NilInSet", tla, cfg, types).expect_err("X in a cfg set");
    assert!(
        refusal.starts_with("NilInSet.types:1:") && refusal.contains("names d, a member of Proc"),
        "{refusal}"
    );
}

#[test]
fn two_function_payloads_of_a_sum_by_kind_are_refused() {
    let tla = "EXTENDS Sequences\nVARIABLES x, y\nInit == x = <<1, 1>> /\\ y = <<1>>\nNext == x' = Append(y, 1) /\\ y' = y";
    let cfg = "INIT Init\nNEXT Next\n";
    for (name, decl) in [
        ("SeqTuple", "type T = L(List(Int)) | P((Int, Int)) by kind"),
        ("SeqMap", "type T = L(List(Int)) | M(Map(Int, Int)) by kind"),
    ] {
        let types = format!("{decl}\nx: T\ny: List(Int)\n");
        let refusal = run(name, tla, cfg, &types).expect_err(name);
        assert!(
            refusal.starts_with(&format!("{name}.types:1:"))
                && refusal.contains("both hold functions of TLA+"),
            "{name}: {refusal}"
        );
    }
}
