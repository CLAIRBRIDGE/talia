use super::*;

fn order(root: &str, others: &[&str], cfg_text: &str) -> Order {
    let cfg = cfg::parse("t.cfg", cfg_text).unwrap();
    let others: Vec<(String, String)> = others
        .iter()
        .map(|text| (parse("m.tla", text).unwrap().name, text.to_string()))
        .collect();
    of_texts(&cfg, "r.tla", root, &|name, _, place| {
        others
            .iter()
            .find(|(other, _)| other == name)
            .map(|(other, text)| (format!("{other}.tla"), text.clone()))
            .ok_or_else(|| Refusal::unsupported(place.clone(), "no text"))
    })
    .unwrap()
}

#[test]
fn the_cfg_comes_first_then_the_start_names_then_identifiers_then_strings() {
    let order = order(
        "---- MODULE R ----\nX == \"zs\"\nzid == 1\n====\n",
        &[],
        "CONSTANT K = \"k\"\n",
    );
    let at = |name: &str| order.rank(name).unwrap();
    assert!(at("k") < at("ENABLED"));
    assert!(at("BOOLEAN") < at("R"));
    assert!(at("zid") < at("zs"));
    assert!(order.rank("$x").is_err());
    assert!(order.rank("WF_").is_err());
    assert!(order.rank("absent").is_err());
}

#[test]
fn the_compared_names_are_the_strings_and_field_names_in_tlcs_order() {
    let order = order(
        "---- MODULE R ----\nA == [zf |-> \"zs\", af |-> 1]\nB(r) == r.bf\nC == [cf : {1}, df : {2}]\nD == \\E x \\in {1} : x = 1\n====\n",
        &[],
        "CONSTANT K = \"k\"\nCONSTANT N = n\n",
    );
    assert_eq!(order.compared(), ["k", "zf", "af", "bf", "cf", "df", "zs"]);
}

#[test]
fn extends_names_come_before_instance_names() {
    let order = order(
        "---- MODULE R ----\nEXTENDS A\nI == INSTANCE B\n====\n",
        &[
            "---- MODULE A ----\nEXTENDS C\n====\n",
            "---- MODULE B ----\nEXTENDS D\n====\n",
            "---- MODULE C ----\n====\n",
            "---- MODULE D ----\n====\n",
        ],
        "",
    );
    assert_eq!(order.parsed, ["R", "A", "C", "B", "D"]);
    assert_eq!(order.semantic, ["C", "A", "D", "B", "R"]);
}
