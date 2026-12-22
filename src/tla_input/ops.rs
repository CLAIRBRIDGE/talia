#[derive(Clone, Copy, Debug)]
pub struct Infix {
    pub low: u8,
    pub high: u8,
    pub left: bool,
}

const fn op(low: u8, high: u8, left: bool) -> Infix {
    Infix { low, high, left }
}

pub fn standard_infix(symbol: &str) -> bool {
    matches!(
        symbol,
        "=>" | "<=>"
            | "\\equiv"
            | "~>"
            | "-+->"
            | "/\\"
            | "\\/"
            | "="
            | "#"
            | "<"
            | ">"
            | "<="
            | ">="
            | "\\in"
            | "\\notin"
            | "\\subseteq"
            | "\\subset"
            | "\\supseteq"
            | "\\supset"
            | "\\cdot"
            | "@@"
            | ":>"
            | "<:"
            | "\\cup"
            | "\\cap"
            | "\\"
            | ".."
            | "+"
            | "-"
            | "*"
            | "/"
            | "\\div"
            | "%"
            | "^"
            | "\\o"
            | "\\X"
    )
}

pub fn synonym(symbol: &str) -> &str {
    match symbol {
        "\\oplus" => "(+)",
        "\\ominus" => "(-)",
        "\\odot" => "(.)",
        "\\oslash" => "(/)",
        "\\otimes" => "(\\X)",
        _ => symbol,
    }
}

pub fn infix(symbol: &str) -> Option<Infix> {
    Some(match symbol {
        "=>" => op(1, 1, false),
        "<=>" | "~>" | "-+->" => op(2, 2, false),
        "/\\" | "\\/" => op(3, 3, true),
        "=" | "#" | "<" | ">" | "<=" | ">=" | "\\in" | "\\notin" | "\\subseteq" | "\\subset"
        | "\\supseteq" | "\\supset" | "\\prec" | "\\preceq" | "\\succ" | "\\succeq"
        | "\\sqsubseteq" | "\\sqsupseteq" | "\\sqsubset" | "\\sqsupset" | "\\approx"
        | "\\asymp" | "\\cong" | "\\doteq" | "\\propto" | "\\sim" | "\\simeq" | "\\ll" | "\\gg"
        | ":=" | "::=" | "|-" | "-|" | "|=" | "=|" => op(5, 5, false),
        "\\cdot" => op(5, 14, true),
        "@@" => op(6, 6, true),
        ":>" | "<:" => op(7, 7, false),
        "\\cup" | "\\cap" => op(8, 8, true),
        "\\" => op(8, 8, false),
        ".." | "..." => op(9, 9, false),
        "##" | "$" | "$$" | "??" | "\\sqcap" | "\\sqcup" | "\\uplus" => op(9, 13, true),
        "!!" => op(9, 13, false),
        "\\wr" => op(9, 14, false),
        "+" | "(+)" | "\\oplus" | "++" => op(10, 10, true),
        "%" => op(10, 11, false),
        "%%" | "|" | "||" => op(10, 11, true),
        "\\X" => op(10, 13, true),
        "-" | "(-)" | "\\ominus" | "--" => op(11, 11, true),
        "*" | "\\o" | "&" | "&&" | "**" | "(.)" | "(\\X)" | "\\star" | "\\bullet" | "\\odot"
        | "\\otimes" | "\\bigcirc" => op(13, 13, true),
        "/" | "//" | "\\div" | "(/)" | "\\oslash" => op(13, 13, false),
        "^" | "^^" => op(14, 14, false),
        _ => return None,
    })
}

pub fn prefix(symbol: &str) -> Option<(u8, u8)> {
    Some(match symbol {
        "~" => (4, 4),
        "[]" | "<>" | "ENABLED" | "UNCHANGED" => (4, 15),
        "SUBSET" | "UNION" | "DOMAIN" => (10, 13),
        "-" => (12, 12),
        _ => return None,
    })
}

pub const UNIT_WORDS: &[&str] = &[
    "VARIABLE",
    "VARIABLES",
    "CONSTANT",
    "CONSTANTS",
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "THEOREM",
    "LEMMA",
    "PROPOSITION",
    "COROLLARY",
    "INSTANCE",
    "LOCAL",
    "RECURSIVE",
    "USE",
    "HIDE",
    "EXTENDS",
];

pub const RESERVED: &[&str] = &[
    "ASSUME",
    "ASSUMPTION",
    "AXIOM",
    "BOOLEAN",
    "CASE",
    "CHOOSE",
    "CONSTANT",
    "CONSTANTS",
    "DOMAIN",
    "ELSE",
    "ENABLED",
    "EXCEPT",
    "EXTENDS",
    "IF",
    "IN",
    "INSTANCE",
    "LET",
    "LOCAL",
    "MODULE",
    "OTHER",
    "SUBSET",
    "THEN",
    "THEOREM",
    "UNCHANGED",
    "UNION",
    "VARIABLE",
    "VARIABLES",
    "WITH",
    "LAMBDA",
    "RECURSIVE",
    "LEMMA",
    "PROPOSITION",
    "COROLLARY",
    "PROOF",
    "BY",
    "OBVIOUS",
    "OMITTED",
    "QED",
    "DEF",
    "DEFS",
    "USE",
    "HIDE",
];
