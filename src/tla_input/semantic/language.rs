use super::graph::LanguageOpId;

const OPS: &[(&str, usize)] = &[
    ("STRING", 0),
    ("FALSE", 0),
    ("TRUE", 0),
    ("BOOLEAN", 0),
    ("=", 2),
    ("/=", 2),
    ("'", 1),
    ("~", 1),
    ("/\\", 2),
    ("\\/", 2),
    ("<=>", 2),
    ("=>", 2),
    ("SUBSET", 1),
    ("UNION", 1),
    ("DOMAIN", 1),
    ("\\subseteq", 2),
    ("\\in", 2),
    ("\\notin", 2),
    ("\\", 2),
    ("\\cap", 2),
    ("\\cup", 2),
    ("\\X", usize::MAX),
    ("~>", 2),
    ("[]", 1),
    ("<>", 1),
    ("ENABLED", 1),
    ("UNCHANGED", 1),
    ("\\cdot", 2),
    ("-+->", 2),
    ("$AngleAct", 2),
    ("$SquareAct", 2),
    ("$BoundedChoose", usize::MAX),
    ("$BoundedExists", usize::MAX),
    ("$BoundedForall", usize::MAX),
    ("$TemporalForall", 1),
    ("$TemporalExists", 1),
    ("$UnboundedChoose", 1),
    ("$UnboundedExists", 1),
    ("$UnboundedForall", 1),
    ("$Case", usize::MAX),
    ("$ConjList", usize::MAX),
    ("$DisjList", usize::MAX),
    ("$Except", usize::MAX),
    ("$FcnApply", 2),
    ("$FcnConstructor", usize::MAX),
    ("$NonRecursiveFcnSpec", 1),
    ("$RecursiveFcnSpec", 1),
    ("$IfThenElse", 3),
    ("$RcdConstructor", usize::MAX),
    ("$RcdSelect", 2),
    ("$SetEnumerate", usize::MAX),
    ("$SetOfAll", usize::MAX),
    ("$SetOfFcns", 2),
    ("$SetOfRcds", usize::MAX),
    ("$SF", 2),
    ("$WF", 2),
    ("$SubsetOf", usize::MAX),
    ("$Tuple", usize::MAX),
];
pub(super) fn lookup(name: &str) -> Option<(LanguageOpId, usize)> {
    let canonical = match name {
        "#" => "/=",
        "\\lnot" | "\\neg" => "~",
        "\\land" => "/\\",
        "\\lor" => "\\/",
        "\\equiv" => "<=>",
        "\\intersect" => "\\cap",
        "\\union" => "\\cup",
        "\\times" => "\\X",
        _ => name,
    };
    OPS.iter()
        .enumerate()
        .find(|(_, (n, _))| *n == canonical)
        .map(|(i, (_, arity))| (LanguageOpId(i), *arity))
}

pub(super) fn entries() -> Vec<(String, LanguageOpId)> {
    OPS.iter()
        .enumerate()
        .map(|(i, (name, _))| ((*name).into(), LanguageOpId(i)))
        .collect()
}

pub(super) fn constructor(e: &crate::tla_input::ast::Expr) -> Option<LanguageOpId> {
    use crate::tla_input::ast::Kind;
    let name = match &e.kind {
        Kind::Bool(true) => "TRUE",
        Kind::Bool(false) => "FALSE",
        Kind::Prime(_) => "'",
        Kind::Unchanged(_) => "UNCHANGED",
        Kind::Enabled(_) => "ENABLED",
        Kind::Always(_) => "[]",
        Kind::Eventually(_) => "<>",
        Kind::Junction(true, _) => "$ConjList",
        Kind::Junction(false, _) => "$DisjList",
        Kind::Apply(..) => "$FcnApply",
        Kind::Field(..) => "$RcdSelect",
        Kind::SetEnum(_) => "$SetEnumerate",
        Kind::SetMap(..) => "$SetOfAll",
        Kind::SetFilter(..) => "$SubsetOf",
        Kind::FnCons(..) => "$FcnConstructor",
        Kind::FnSet(..) => "$SetOfFcns",
        Kind::Record(_) => "$RcdConstructor",
        Kind::RecordSet(_) => "$SetOfRcds",
        Kind::Except(..) => "$Except",
        Kind::Tuple(_) => "$Tuple",
        Kind::If(..) => "$IfThenElse",
        Kind::Case(..) => "$Case",
        Kind::Quant(all, bs, _) => match (*all, bs.iter().any(|b| b.domain.is_some())) {
            (true, true) => "$BoundedForall",
            (false, true) => "$BoundedExists",
            (true, false) => "$UnboundedForall",
            (false, false) => "$UnboundedExists",
        },
        Kind::Choose(b, _) => {
            if b.domain.is_some() {
                "$BoundedChoose"
            } else {
                "$UnboundedChoose"
            }
        }
        Kind::Action(true, ..) => "$SquareAct",
        Kind::Action(false, ..) => "$AngleAct",
        Kind::Fair(true, ..) => "$SF",
        Kind::Fair(false, ..) => "$WF",
        _ => return None,
    };
    lookup(name).map(|(id, _)| id)
}

pub(super) fn arity(id: LanguageOpId) -> usize {
    OPS[id.0].1
}

pub(super) fn name(id: LanguageOpId) -> &'static str {
    OPS[id.0].0
}
