use super::*;

impl NameTable {
    pub fn translate_text(&self, text: &str) -> String {
        let mut output = String::with_capacity(text.len());
        let mut rest = text;
        while let Some(first) = rest.chars().next() {
            if ends_run(first) {
                output.push(first);
                rest = &rest[first.len_utf8()..];
                continue;
            }
            let (run, after) = rest.split_at(rest.find(ends_run).unwrap_or(rest.len()));
            if is_place(run) {
                output.push_str(run);
            } else {
                self.translate_words(run, &mut output);
            }
            rest = after;
        }
        output
    }

    fn translate_words(&self, text: &str, output: &mut String) {
        let mut rest = text;
        while let Some(first) = rest.chars().next() {
            let renamed = generated_names::prefix(rest);
            let word = &rest[renamed.unwrap_or(0)..];
            let word = &word[..word.find(|c| !is_word(c)).unwrap_or(word.len())];
            if renamed.is_some() {
                output.push_str(word);
                rest = &rest[renamed.unwrap_or(0) + word.len()..];
            } else if word.is_empty() {
                output.push(first);
                rest = &rest[first.len_utf8()..];
            } else {
                output.push_str(self.display(word));
                rest = &rest[word.len()..];
            }
        }
    }

    pub(crate) fn binder_text(&self, text: &str) -> String {
        let text = generated_names::authored_text(text);
        let mut output = String::with_capacity(text.len());
        let mut rest = text.as_ref();
        while let Some(first) = rest.chars().next() {
            let word = &rest[..rest.find(|c| !is_word(c)).unwrap_or(rest.len())];
            if word.is_empty() {
                output.push(first);
                rest = &rest[first.len_utf8()..];
                continue;
            }
            if first.is_ascii_uppercase() {
                output.push_str(self.display(word));
            } else {
                output.push_str(word);
            }
            rest = &rest[word.len()..];
        }
        output
    }
}

fn is_word(character: char) -> bool {
    character.is_ascii_alphanumeric() || character == '_'
}

fn ends_run(character: char) -> bool {
    character.is_whitespace() || matches!(character, '(' | ')' | ',' | ';' | '"' | '`' | '{' | '}')
}

fn is_place(run: &str) -> bool {
    let file = run
        .match_indices(".tal")
        .any(|(at, _)| matches!(run[at + 4..].chars().next(), None | Some('[' | ']' | ':')));
    file || has_line_and_column(run)
}

fn has_line_and_column(run: &str) -> bool {
    let run = run.strip_suffix(':').unwrap_or(run);
    let mut parts = run.rsplitn(3, ':');
    let digits = |part: Option<&str>| {
        part.is_some_and(|part| !part.is_empty() && part.bytes().all(|byte| byte.is_ascii_digit()))
    };
    let (column, line, file) = (parts.next(), parts.next(), parts.next());
    digits(column) && digits(line) && file.is_some_and(|file| !file.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table() -> NameTable {
        let mut names = NameTable::default();
        names.insert("main".into(), "main".into(), "main.main".into());
        names.insert("cell__main".into(), "main".into(), "cell.main".into());
        names.insert("a__n".into(), "a.n".into(), "a.n".into());
        names
    }

    #[test]
    fn a_place_keeps_its_words_and_a_name_gets_its_display() {
        let names = table();
        assert_eq!(
            names.translate_text(
                "overlapping updates to a__n; first write at cell.tal[main.tal::a]:13:5"
            ),
            "overlapping updates to a.n; first write at cell.tal[main.tal::a]:13:5"
        );
        assert_eq!(
            names.translate_text("Talia main.tal:18:18: key; first key at main.tal:18:11."),
            "Talia main.tal:18:18: key; first key at main.tal:18:11."
        );
        assert_eq!(
            names.translate_text("in talia:option:3:5, (main.tal) and \"lib/main.tal\""),
            "in talia:option:3:5, (main.tal) and \"lib/main.tal\""
        );
        assert_eq!(
            names.translate_text("spec main reads cell__main and a__n'"),
            "spec main.main reads cell.main and a.n'"
        );
        assert_eq!(names.translate_text("x.talk: main"), "x.talk: main.main");
    }

    #[test]
    fn a_renamed_binder_shows_the_name_that_the_user_wrote() {
        let mut names = table();
        names.insert("Cell__Used".into(), "Used".into(), "cell.Used".into());
        assert_eq!(
            names.translate_text("a__n'[$index_i] == $local_main + ($local_2$n, k)"),
            "a.n'[i] == main + (n, k)"
        );
        assert_eq!(
            names.translate_text("duplicate local binding $local_n"),
            "duplicate local binding n"
        );
        assert_eq!(names.translate_text("$enabled$go"), "$enabled$go");
        assert_eq!(names.binder_text("$local_n"), "n");
        assert_eq!(names.binder_text("($local_p, main)"), "(p, main)");
        assert_eq!(
            names.binder_text("Cell__Used(k: $local_p, ..)"),
            "Used(k: p, ..)"
        );
        assert_eq!(names.binder_text("(Cell__Used, w)"), "(Used, w)");
    }
}
