use super::{graph::LanguageOpId, language, signatures::Level};
use Level::*;

pub(super) struct LanguageSignature {
    pub name: &'static str,
    pub base: Level,
    pub ceilings: Vec<Level>,
    pub weights: Vec<bool>,
}
pub(super) fn signature(id: LanguageOpId, arity: usize) -> LanguageSignature {
    let name = language::name(id);
    let (base, ceilings, contributes) = match name {
        "'" | "UNCHANGED" => (Action, vec![State; arity], false),
        "ENABLED" => (State, vec![Action; arity], false),
        "\\cdot" => (Action, vec![Action; arity], false),
        "$SquareAct" | "$AngleAct" => (Action, vec![Action, State], false),
        "$WF" | "$SF" => (Temporal, vec![State, Action], false),
        "[]" | "<>" | "~>" | "-+->" | "$TemporalForall" | "$TemporalExists" => {
            (Temporal, vec![Temporal; arity], false)
        }
        "~"
        | "/\\"
        | "\\/"
        | "<=>"
        | "=>"
        | "$Case"
        | "$ConjList"
        | "$DisjList"
        | "$FcnConstructor"
        | "$NonRecursiveFcnSpec"
        | "$RecursiveFcnSpec"
        | "$IfThenElse"
        | "$RcdConstructor"
        | "$BoundedExists"
        | "$BoundedForall"
        | "$UnboundedExists"
        | "$UnboundedForall" => (Constant, vec![Temporal; arity], true),
        "$RcdSelect" => (Constant, vec![Action, Constant], true),
        _ => (Constant, vec![Action; arity], true),
    };
    let name = match name {
        "~" => "\\lnot",
        "/\\" => "\\land",
        "\\/" => "\\lor",
        "<=>" => "\\equiv",
        "\\cap" => "\\intersect",
        "\\cup" => "\\union",
        "\\X" => "\\times",
        other => other,
    };
    LanguageSignature {
        name,
        base,
        ceilings,
        weights: vec![contributes; arity],
    }
}
