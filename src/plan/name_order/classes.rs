const START: &str = include_str!("tlc-1.7.4-start.txt");
const WORDS: &str = include_str!("tlc-1.7.4-words.txt");

pub(crate) const GENERATED_MODULE_NAMES: &[&str] = &[
    "Model",
    "Integers",
    "FiniteSets",
    "Sequences",
    "Functions",
    "TLC",
    "TaliaNameOrder",
];

const LARGEST_NUMERAL: u64 = 2_147_483_647;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Class {
    Field,
    Numeral,
    Literal,
    Fixed(Fixed),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Fixed {
    Start,
    Keyword,
    RefusedKeyword,
    Symbol,
    Module,
    EnumValue(String, String),
}

pub(crate) fn start_names() -> impl Iterator<Item = &'static str> {
    data_lines(START)
}

pub(crate) fn reserved_words() -> impl Iterator<Item = (&'static str, &'static str)> {
    data_lines(WORDS).map(|line| {
        line.split_once(' ')
            .expect("word and result in tlc-1.7.4-words.txt")
    })
}

fn data_lines(text: &'static str) -> impl Iterator<Item = &'static str> {
    text.lines()
        .filter(|line| !line.starts_with("# ") && !line.is_empty())
}

pub(crate) fn classify(
    name: &str,
    enum_values: &std::collections::BTreeMap<String, (String, String)>,
) -> Class {
    if let Some((owner, value)) = enum_values.get(name) {
        return Class::Fixed(Fixed::EnumValue(owner.clone(), value.clone()));
    }
    if start_names().any(|start| start == name) {
        return Class::Fixed(Fixed::Start);
    }
    if let Some((_, result)) = reserved_words().find(|(word, _)| *word == name) {
        return Class::Fixed(if result == "stops" {
            Fixed::RefusedKeyword
        } else {
            Fixed::Keyword
        });
    }
    if GENERATED_MODULE_NAMES.contains(&name) {
        return Class::Fixed(Fixed::Module);
    }
    let symbol =
        !name.chars().any(char::is_whitespace) && !name.chars().any(|c| c.is_ascii_alphanumeric());
    if name.is_ascii()
        && !name.is_empty()
        && (symbol || name.starts_with('\\') || name.starts_with('$'))
    {
        return Class::Fixed(Fixed::Symbol);
    }
    if is_numeral(name) {
        return Class::Numeral;
    }
    if is_field_name(name) {
        return Class::Field;
    }
    Class::Literal
}

fn is_numeral(name: &str) -> bool {
    (name == "0"
        || (name.starts_with(|c: char| ('1'..='9').contains(&c))
            && name.chars().all(|c| c.is_ascii_digit())))
        && name
            .parse::<u64>()
            .is_ok_and(|value| value <= LARGEST_NUMERAL)
}

fn is_field_name(name: &str) -> bool {
    !name.is_empty()
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && name.chars().any(|c| c.is_ascii_alphabetic())
        && !((name.starts_with("WF_") || name.starts_with("SF_")) && name.len() > 3)
}

impl Fixed {
    pub(crate) fn reason(&self) -> String {
        match self {
            Fixed::Start => "TLC knows this name before it reads any module, so it has a fixed \
                             place in TLC's order of names"
                .into(),
            Fixed::Keyword => "it is a TLA+ keyword: TLC places it where the TLA+ text uses the \
                               keyword, and your model does not decide that place"
                .into(),
            Fixed::RefusedKeyword => "it is a TLA+ keyword: Talia orders a string of this form as \
                                      a TLA+ name, and TLA+ does not accept this keyword as a name"
                .into(),
            Fixed::Symbol => "it has the form of a TLA+ operator symbol, and TLC can place such a \
                              symbol where the TLA+ text uses it, not where your model writes it"
                .into(),
            Fixed::Module => "Talia's TLA+ text can use this name as a module or definition name \
                              before the order of names is set"
                .into(),
            Fixed::EnumValue(owner, value) => format!(
                "Talia gives this name to the value {value} of enum {owner} in the TLC \
                 configuration, which TLC reads before the TLA+ text"
            ),
        }
    }
}
