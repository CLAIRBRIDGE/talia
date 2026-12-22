use super::forms15::{place, refused};
use super::*;

const EQUAL: &[&str] = &[
    "A1", "A2", "A3", "B", "B2", "C", "C7c", "D", "E", "G", "Gb1a", "Gb1b", "Gb3", "H", "H2", "I",
    "I3a", "I3b", "I3c", "I3d", "J", "J2", "J3", "J4", "K", "K2", "K3", "M", "N", "O", "P",
];

#[test]
fn modscope_names_resolve_in_the_module_that_writes_them() {
    if !tlc_available("modscope_names_resolve_in_the_module_that_writes_them") {
        return;
    }
    for case in EQUAL {
        let spec = format!("modscope/Scope{case}");
        assert_equal(
            &spec,
            &format!("{spec}.cfg"),
            &[("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        );
    }
}

#[test]
fn modscope_bindings_that_talia_or_tlc_read_otherwise_are_refused() {
    let symbol = |name: &str| {
        format!(
            "a definition, parameter or CONSTANT named by the standard operator symbol {name}: Talia reads {name} as the operator of the standard modules wherever it is written"
        )
    };
    let variable = |name: &str, module: &str| {
        format!(
            "{name} here is the operator of the standard module {module}, and the spec declares a VARIABLE {name}: TLC 1.7.4 stops on this (\"In evaluation, the identifier {name} is either undefined or not an operator\")"
        )
    };
    let limit = |op: &str, module: &str| {
        format!(
            "the cfg changes {op}, an operator of the standard module {module}, in a form that Talia does not import; Talia imports only the plain form `{op} <- Name` when no module gives the name {op} another meaning"
        )
    };
    let cases: Vec<(&str, &str, &str, String)> = vec![
        ("A5", "A5", "4:1", symbol("+")),
        ("A6", "A6", "4:1", symbol("\\o")),
        ("B1a", "B1a", "4:12", symbol("+")),
        ("B1b", "B1b", "5:1", symbol("+")),
        ("B1c", "B1cLib", "2:10", String::from("a CONSTANT named by the standard operator symbol +: Talia reads + as the operator of the standard modules wherever it is written")),
        ("B1d", "B1dLib", "2:1", symbol("+")),
        ("I2", "I2Lib", "3:9", variable("Len", "Sequences")),
        ("I2n", "I2nLib", "3:14", variable("Nat", "Naturals")),
        ("Gl1b", "Gl1b", "6:8", "a SYMMETRY of this shape (census TLC7)".into()),
        ("Gb3c", "Gb3c", "6:38", "WITH F <- G: the definition Use of ScopeGb3cLib calls F inside the scope of a bound name G; the import renames F by name, so that call would mean the bound G".into()),
        ("C7b", "C7b.cfg", "4:10", "the cfg replaces Len, which the root module neither defines, declares nor reaches through a standard module: TLC 1.7.4 stops on this cfg (\"the identifier Len does not appear in the specification\")".into()),
        ("Gb2", "Gb2.cfg", "4:10", limit("Len", "Sequences")),
        ("Gr2a", "Gr2a.cfg", "4:10", limit("Len", "Sequences")),
        ("Gr2b", "Gr2b.cfg", "4:10", limit("Len", "Sequences")),
        ("Gr2c", "Gr2c.cfg", "4:10", limit("Len", "Sequences")),
        ("Gs1", "Gs1.cfg", "4:10", limit("Len", "Sequences")),
        ("Gs1n", "Gs1n.cfg", "4:10", limit("Len", "Sequences")),
        ("C7a", "C7a.cfg", "4:10", limit("Len", "Sequences")),
        ("R4a", "R4a.cfg", "4:10", limit("Len", "Sequences")),
        ("R4b", "R4b.cfg", "4:10", limit("Len", "Sequences")),
        ("R4c", "R4c.cfg", "4:10", limit("Nat", "Naturals")),
        ("Gs2", "Gs2.cfg", "4:10", "the cfg replaces Foo, which the root module neither defines, declares nor reaches through a standard module: TLC 1.7.4 stops on this cfg (\"the identifier Foo does not appear in the specification\")".into()),
    ];
    for (case, file, at, text) in &cases {
        let spec = format!("modscope/Scope{case}");
        let at = if let Some(cfg) = file.strip_suffix(".cfg") {
            format!(
                "{}:{at}",
                fixture(&format!("modscope/Scope{cfg}.cfg")).display()
            )
        } else {
            place(&format!("modscope/Scope{file}"), at)
        };
        refused(&spec, &format!("{spec}.cfg"), &at, text);
    }
}

#[test]
fn modscope_scoped_standard_value_is_refused_but_plain_replacement_imports() {
    refused(
        "modscope/ScopeR4c",
        "modscope/ScopeR4cScoped.cfg",
        &format!("{}:4:10", fixture("modscope/ScopeR4cScoped.cfg").display()),
        "the cfg changes Nat, an operator of the standard module Naturals, in a form that Talia does not import; Talia imports only the plain form `Nat <- Name` when no module gives the name Nat another meaning",
    );
    super::forms15::imported("modscope/ScopeC7c", "modscope/ScopeC7c.cfg");
}

#[test]
fn modscope_a_keyed_standard_operator_keeps_its_rules() {
    refused(
        "modscope/ScopeHeadQuant",
        "modscope/ScopeHeadQuant.cfg",
        &place("modscope/ScopeHeadQuant", "11:19"),
        "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops (TLC tests the elements in its order and stops at the first that decides; Talia would test them in another order)",
    );
    refused(
        "modscope/ScopeTlcGet",
        "modscope/ScopeTlcGet.cfg",
        &place("modscope/ScopeTlcGetLib", "3:10"),
        "TLCGet(\"level\"), the depth of the state in TLC's search: Talia does not give this value in an imported spec yet; write the depth as a variable of the spec",
    );
    refused(
        "modscope/ScopePropHead",
        "modscope/ScopePropHead.cfg",
        &place("modscope/ScopePropHeadAbs", "4:28"),
        "fairness inside PROPERTY P: P (ScopePropHead.tla:12:1) -> Abs!P (ScopePropHeadAbs.tla:5:1) [INSTANCE Abs of ScopePropHeadAbs at ScopePropHead.tla:10:1]: a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved",
    );
}
