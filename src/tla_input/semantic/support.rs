use super::{
    OverrideClass, ResolverProfile,
    graph::{ScopeGraph, SymbolId, SymbolKind},
    source::SourceGraph,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeEntryId {
    pub module: String,
    pub operator: String,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallConvention {
    Value,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnsupportedReason {
    pub code: &'static str,
    pub text: String,
    pub module: String,
    pub operator: String,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OverrideSupport {
    Supported {
        entry: NativeEntryId,
        convention: CallConvention,
    },
    Unsupported(UnsupportedReason),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JavaOverride {
    None,
    Loaded {
        class_identity: String,
        mapped_method: String,
        source_symbol: SymbolId,
        support: OverrideSupport,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvaluationSupport {
    Text,
    Native(NativeEntryId),
    RetainedUnsupported(UnsupportedReason),
}
#[derive(Clone, Debug)]
pub struct SymbolSupport {
    pub symbol: SymbolId,
    pub evaluation: EvaluationSupport,
    pub java: JavaOverride,
}

const BUILTIN: &[(&str, &[(&str, &str)])] = &[
    (
        "Naturals",
        &[
            ("Nat", "Nat"),
            ("Plus", "+"),
            ("Minus", "-"),
            ("Times", "*"),
            ("LT", "<"),
            ("LE", "\\leq"),
            ("GT", ">"),
            ("GEQ", "\\geq"),
            ("DotDot", ".."),
            ("Divide", "\\div"),
            ("Mod", "%"),
            ("Expt", "^"),
        ],
    ),
    (
        "Integers",
        &[
            ("Int", "Int"),
            ("Nat", "Nat"),
            ("Plus", "+"),
            ("Minus", "-"),
            ("Times", "*"),
            ("LT", "<"),
            ("LE", "\\leq"),
            ("GT", ">"),
            ("GEQ", "\\geq"),
            ("DotDot", ".."),
            ("Neg", "-."),
            ("Divide", "\\div"),
            ("Mod", "%"),
            ("Expt", "^"),
        ],
    ),
    (
        "Sequences",
        &[
            ("Seq", "Seq"),
            ("Len", "Len"),
            ("Head", "Head"),
            ("Tail", "Tail"),
            ("Cons", "Cons"),
            ("Append", "Append"),
            ("Concat", "\\o"),
            ("SelectInSeq", "SelectInSeq"),
            ("Remove", "Remove"),
            ("SubSeq", "SubSeq"),
            ("SelectSeq", "SelectSeq"),
            ("Insert", "Insert"),
        ],
    ),
    (
        "FiniteSets",
        &[
            ("IsFiniteSet", "IsFiniteSet"),
            ("Cardinality", "Cardinality"),
            ("setToList", "setToList"),
            ("listToSet", "listToSet"),
            ("appendSetToList", "appendSetToList"),
            ("deleteSetFromList", "deleteSetFromList"),
            ("keepSetFromList", "keepSetFromList"),
        ],
    ),
    (
        "TLC",
        &[
            ("Print", "Print"),
            ("ToString", "ToString"),
            ("Assert", "Assert"),
            ("JavaTime", "JavaTime"),
            ("TLCGet", "TLCGet"),
            ("MakeFcn", ":>"),
            ("CombineFcn", "@@"),
            ("SortSeq", "SortSeq"),
            ("Permutations", "Permutations"),
            ("RandomElement", "RandomElement"),
            ("Any", "Any"),
            ("FApply", "FApply"),
            ("FSum", "FSum"),
        ],
    ),
    (
        "Bags",
        &[
            ("EmptyBag", "EmptyBag"),
            ("IsABag", "IsABag"),
            ("BagCardinality", "BagCardinality"),
            ("BagIn", "BagIn"),
            ("CopiesIn", "CopiesIn"),
            ("BagCup", "\\oplus"),
            ("BagDiff", "\\ominus"),
            ("BagUnion", "BagUnion"),
            ("SqSubseteq", "\\sqsubseteq"),
            ("BagOfAll", "BagOfAll"),
            ("SubBag", "SubBag"),
            ("BagToSet", "BagToSet"),
            ("SetToBag", "SetToBag"),
        ],
    ),
    (
        "Randomization",
        &[
            ("RandomSubset", "RandomSubset"),
            ("RandomSetOfSubsets", "RandomSetOfSubsets"),
            ("RandomSubsetSet", "RandomSubsetSet"),
        ],
    ),
];

fn class_identity(module: &str) -> String {
    format!("tlc2.module.{module}")
}

pub fn builtin_classes() -> Vec<OverrideClass> {
    BUILTIN
        .iter()
        .map(|(module, _)| OverrideClass {
            module: (*module).into(),
            class_identity: class_identity(module),
            byte_digest: None,
            support_boundary: crate::tla_input::java_out::MODULES
                .contains(module)
                .then(|| "reached use refused (java_out.rs)".into()),
        })
        .collect()
}

fn mapped_method(class: &str, operator: &str) -> Option<&'static str> {
    BUILTIN
        .iter()
        .find(|(module, _)| class_identity(module) == class)
        .and_then(|(_, methods)| {
            methods
                .iter()
                .find(|(_, tla)| {
                    super::syntax::canonical(tla) == super::syntax::canonical(operator)
                })
                .map(|(java, _)| *java)
        })
}

fn unsupported(module: &str, operator: &str) -> UnsupportedReason {
    UnsupportedReason {
        code: "java-only-module",
        text: format!(
            "{operator} of the module {module}: the module exists only as Java code in TLC (census V3)"
        ),
        module: module.into(),
        operator: operator.into(),
    }
}

pub(super) fn records(
    profile: &ResolverProfile,
    source: &SourceGraph,
    scope: &ScopeGraph,
) -> Vec<SymbolSupport> {
    scope
        .symbols
        .iter()
        .filter(|s| !matches!(s.kind, SymbolKind::Formal | SymbolKind::Bound))
        .map(|s| {
            let module = source.module(s.owner).name.as_str();
            let evaluation = if crate::tla_input::java_out::MODULES.contains(&module) {
                EvaluationSupport::RetainedUnsupported(unsupported(module, &s.name))
            } else if crate::tla_input::load::is_standard(module) {
                EvaluationSupport::Native(NativeEntryId {
                    module: module.into(),
                    operator: s.name.clone(),
                })
            } else {
                EvaluationSupport::Text
            };
            let java = profile
                .override_classes
                .iter()
                .find(|c| c.module == module)
                .and_then(|c| {
                    let method = mapped_method(&c.class_identity, &s.name)?;
                    let support = match &evaluation {
                        EvaluationSupport::Native(entry) => OverrideSupport::Supported {
                            entry: entry.clone(),
                            convention: CallConvention::Value,
                        },
                        EvaluationSupport::RetainedUnsupported(reason) => {
                            OverrideSupport::Unsupported(reason.clone())
                        }
                        EvaluationSupport::Text => {
                            OverrideSupport::Unsupported(UnsupportedReason {
                                code: "no-native-entry",
                                text: format!(
                                    "{} of the module {module}: Talia evaluates its TLA+ text, not TLC's Java method",
                                    s.name
                                ),
                                module: module.into(),
                                operator: s.name.clone(),
                            })
                        }
                    };
                    Some(JavaOverride::Loaded {
                        class_identity: c.class_identity.clone(),
                        mapped_method: method.into(),
                        source_symbol: s.id,
                        support,
                    })
                })
                .unwrap_or(JavaOverride::None);
            SymbolSupport {
                symbol: s.id,
                evaluation,
                java,
            }
        })
        .collect()
}
