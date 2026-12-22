use super::Place;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Word(String),
    Number(i64),
    Str(String),
    Op(String),
    Sub,
    Fair(bool),
    Dashes,
    Equals,
    Comment(String),
    BlockComment(String),
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub line: usize,
    pub col: usize,
}

impl Token {
    pub fn comment(&self) -> Option<&str> {
        match &self.tok {
            Tok::Comment(body) | Tok::BlockComment(body) => Some(body),
            _ => None,
        }
    }
    pub fn place(&self, file: &str) -> Place {
        Place::new(file, self.line, self.col)
    }
    pub fn is_op(&self, text: &str) -> bool {
        matches!(&self.tok, Tok::Op(op) if op == text)
    }
    pub fn is_word(&self, text: &str) -> bool {
        matches!(&self.tok, Tok::Word(word) if word == text)
    }
}

const SYMBOLS: &[&str] = &[
    "<=>", "|->", "-+->", "...", "::=", "(+)", "(-)", "(.)", "(/)", "(\\X)", "<<", ">>", "=>",
    "==", "=<", "=|", "/=", "/\\", "\\/", "<>", "[]", "->", "<-", "~>", "..", "::", ":>", ":=",
    "@@", "<=", ">=", "<:", "|-", "|=", "||", "&&", "++", "--", "**", "//", "^^", "##", "%%", "$$",
    "??", "!!", "^+", "^*", "^#", "-|", "+", "-", "*", "/", "%", "^", "<", ">", "=", "#", "~", "(",
    ")", "[", "]", "{", "}", ",", ":", ".", "|", "!", "@", "'", "&", "$", "?", ";",
];

const BACKSLASH_WORDS: &[&str] = &[
    "",
    "A",
    "E",
    "AA",
    "EE",
    "forall",
    "exists",
    "b",
    "h",
    "approx",
    "asymp",
    "bigcirc",
    "bullet",
    "cap",
    "cdot",
    "circ",
    "cong",
    "cup",
    "div",
    "doteq",
    "equiv",
    "geq",
    "gg",
    "in",
    "intersect",
    "land",
    "leq",
    "ll",
    "lnot",
    "lor",
    "neg",
    "notin",
    "o",
    "odot",
    "ominus",
    "oplus",
    "oslash",
    "otimes",
    "prec",
    "preceq",
    "propto",
    "sim",
    "simeq",
    "sqcap",
    "sqcup",
    "sqsubset",
    "sqsubseteq",
    "sqsupset",
    "sqsupseteq",
    "star",
    "subset",
    "subseteq",
    "succ",
    "succeq",
    "supset",
    "supseteq",
    "times",
    "union",
    "uplus",
    "wr",
    "X",
];

pub fn lex(file: &str, text: &str) -> Result<Vec<Token>, super::Refusal> {
    let chars: Vec<char> = text.chars().collect();
    let mut tokens = Vec::new();
    let (mut at, mut line, mut col) = (0usize, 1usize, 1usize);
    let error =
        |line, col, message: &str| super::Refusal::syntax(Place::new(file, line, col), message);
    while at < chars.len() {
        let c = chars[at];
        if c == '\n' {
            at += 1;
            line += 1;
            col = 1;
            continue;
        }
        if c.is_whitespace() {
            at += 1;
            col += 1;
            continue;
        }
        let (start_line, start_col) = (line, col);
        let advance = |count: usize, at: &mut usize, line: &mut usize, col: &mut usize| {
            for _ in 0..count {
                if chars[*at] == '\n' {
                    *line += 1;
                    *col = 1;
                } else {
                    *col += 1;
                }
                *at += 1;
            }
        };
        if c == '\\' && chars.get(at + 1) == Some(&'*') {
            let end = chars[at..]
                .iter()
                .position(|&x| x == '\n')
                .map_or(chars.len(), |n| at + n);
            let body: String = chars[at + 2..end].iter().collect();
            advance(end - at, &mut at, &mut line, &mut col);
            tokens.push(Token {
                tok: Tok::Comment(body),
                line: start_line,
                col: start_col,
            });
            continue;
        }
        if c == '(' && chars.get(at + 1) == Some(&'*') {
            let mut depth = 0usize;
            let mut end = at;
            loop {
                if end + 1 >= chars.len() {
                    return Err(error(start_line, start_col, "comment not closed"));
                }
                if chars[end] == '(' && chars[end + 1] == '*' {
                    depth += 1;
                    end += 2;
                } else if chars[end] == '*' && chars[end + 1] == ')' {
                    depth -= 1;
                    end += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    end += 1;
                }
            }
            let body: String = chars[at + 2..end - 2].iter().collect();
            advance(end - at, &mut at, &mut line, &mut col);
            tokens.push(Token {
                tok: Tok::BlockComment(body),
                line: start_line,
                col: start_col,
            });
            continue;
        }
        if (c == '-' || c == '=') && chars[at..].iter().take(4).filter(|&&x| x == c).count() == 4 {
            let run = chars[at..].iter().take_while(|&&x| x == c).count();
            advance(run, &mut at, &mut line, &mut col);
            tokens.push(Token {
                tok: if c == '-' { Tok::Dashes } else { Tok::Equals },
                line: start_line,
                col: start_col,
            });
            continue;
        }
        if c == '"' {
            let mut value = String::new();
            let mut end = at + 1;
            loop {
                match chars.get(end) {
                    None | Some('\n') => {
                        return Err(error(start_line, start_col, "string not closed"));
                    }
                    Some('"') => break,
                    Some('\\') => {
                        let escaped = match chars.get(end + 1) {
                            Some('n') => '\n',
                            Some('t') => '\t',
                            Some('r') => '\r',
                            Some('f') => '\u{c}',
                            Some('"') => '"',
                            Some('\\') => '\\',
                            _ => return Err(error(line, col + end - at, "unknown string escape")),
                        };
                        value.push(escaped);
                        end += 2;
                    }
                    Some(&other) => {
                        value.push(other);
                        end += 1;
                    }
                }
            }
            advance(end + 1 - at, &mut at, &mut line, &mut col);
            tokens.push(Token {
                tok: Tok::Str(value),
                line: start_line,
                col: start_col,
            });
            continue;
        }
        if c.is_ascii_alphanumeric() || c == '_' {
            let run = chars[at..]
                .iter()
                .take_while(|x| x.is_ascii_alphanumeric() || **x == '_')
                .count();
            let word: String = chars[at..at + run].iter().collect();
            let after_bracket = matches!(tokens.last(), Some(Token { tok: Tok::Op(op), line: l, col: k })
                if (op == "]" || op == ">>") && *l == line && k + op.len() == col);
            if c == '_' && after_bracket {
                advance(1, &mut at, &mut line, &mut col);
                tokens.push(Token {
                    tok: Tok::Sub,
                    line: start_line,
                    col: start_col,
                });
                continue;
            }
            if word.starts_with("WF_") || word.starts_with("SF_") {
                advance(3, &mut at, &mut line, &mut col);
                tokens.push(Token {
                    tok: Tok::Fair(word.starts_with('S')),
                    line: start_line,
                    col: start_col,
                });
                continue;
            }
            if word.chars().all(|x| x.is_ascii_digit()) {
                if chars.get(at + run) == Some(&'.')
                    && chars.get(at + run + 1).is_some_and(char::is_ascii_digit)
                {
                    return Err(super::Refusal::unsupported(
                        Place::new(file, line, col),
                        "a real number",
                    ));
                }
                let value = word
                    .parse::<i64>()
                    .map_err(|_| error(start_line, start_col, "integer literal too large"))?;
                advance(run, &mut at, &mut line, &mut col);
                tokens.push(Token {
                    tok: Tok::Number(value),
                    line: start_line,
                    col: start_col,
                });
                continue;
            }
            advance(run, &mut at, &mut line, &mut col);
            tokens.push(Token {
                tok: Tok::Word(word),
                line: start_line,
                col: start_col,
            });
            continue;
        }
        if c == '\\' && chars.get(at + 1) != Some(&'/') {
            let run = chars[at + 1..]
                .iter()
                .take_while(|x| x.is_ascii_alphabetic())
                .count();
            let word: String = chars[at..at + 1 + run].iter().collect();
            if !BACKSLASH_WORDS.contains(&&word[1..]) {
                return Err(error(
                    start_line,
                    start_col,
                    &format!("{word} is not a TLA+ symbol"),
                ));
            }
            let op = match word.as_str() {
                "\\" => "\\".to_string(),
                "\\land" => "/\\".into(),
                "\\lor" => "\\/".into(),
                "\\lnot" | "\\neg" => "~".into(),
                "\\union" => "\\cup".into(),
                "\\intersect" => "\\cap".into(),
                "\\times" => "\\X".into(),
                "\\leq" => "<=".into(),
                "\\geq" => ">=".into(),
                "\\equiv" => "<=>".into(),
                "\\circ" => "\\o".into(),
                _ => word.clone(),
            };
            advance(1 + run, &mut at, &mut line, &mut col);
            tokens.push(Token {
                tok: Tok::Op(op),
                line: start_line,
                col: start_col,
            });
            continue;
        }
        let rest: String = chars[at..(at + 5).min(chars.len())].iter().collect();
        let Some(symbol) = SYMBOLS.iter().find(|symbol| rest.starts_with(**symbol)) else {
            return Err(error(
                start_line,
                start_col,
                &format!("unexpected character {c:?}"),
            ));
        };
        let symbol = match *symbol {
            "=<" => "<=",
            "/=" => "#",
            other => other,
        };
        advance(symbol_len(&rest), &mut at, &mut line, &mut col);
        tokens.push(Token {
            tok: Tok::Op(symbol.into()),
            line: start_line,
            col: start_col,
        });
    }
    Ok(tokens)
}

fn symbol_len(rest: &str) -> usize {
    SYMBOLS
        .iter()
        .find(|symbol| rest.starts_with(**symbol))
        .map_or(1, |symbol| symbol.chars().count())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(text: &str) -> Vec<Tok> {
        lex("t.tla", text)
            .unwrap()
            .into_iter()
            .map(|token| token.tok)
            .collect()
    }

    #[test]
    fn subscripts_and_fairness() {
        assert_eq!(
            kinds("[][Next]_vars /\\ WF_<<x>>(A)"),
            vec![
                Tok::Op("[]".into()),
                Tok::Op("[".into()),
                Tok::Word("Next".into()),
                Tok::Op("]".into()),
                Tok::Sub,
                Tok::Word("vars".into()),
                Tok::Op("/\\".into()),
                Tok::Fair(false),
                Tok::Op("<<".into()),
                Tok::Word("x".into()),
                Tok::Op(">>".into()),
                Tok::Op("(".into()),
                Tok::Word("A".into()),
                Tok::Op(")".into()),
            ]
        );
    }

    #[test]
    fn comments_nest_and_keep_their_text() {
        let tokens = lex("t.tla", "a (* x (* y *) z *) \\* @talia: Int\nb").unwrap();
        assert_eq!(tokens.len(), 4);
        assert_eq!(tokens[1].tok, Tok::BlockComment(" x (* y *) z ".into()));
        assert_eq!(tokens[2].tok, Tok::Comment(" @talia: Int".into()));
        assert_eq!((tokens[3].line, tokens[3].col), (2, 1));
    }

    #[test]
    fn module_lines_and_aliases() {
        assert_eq!(
            kinds("---- MODULE M ----\na \\union b /= c =< d\n===="),
            vec![
                Tok::Dashes,
                Tok::Word("MODULE".into()),
                Tok::Word("M".into()),
                Tok::Dashes,
                Tok::Word("a".into()),
                Tok::Op("\\cup".into()),
                Tok::Word("b".into()),
                Tok::Op("#".into()),
                Tok::Word("c".into()),
                Tok::Op("<=".into()),
                Tok::Word("d".into()),
                Tok::Equals,
            ]
        );
    }
}
