use crate::forms_text::{Files, TextForm};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Place {
    pub file: String,
    pub line: usize,
    pub column: usize,
}

pub fn split_places(text: &str) -> (String, Vec<Place>) {
    let mut out = String::with_capacity(text.len());
    let mut places = Vec::new();
    let mut token = String::new();
    let mut flush = |token: &mut String, out: &mut String| {
        match place_of(token) {
            Some((place, tail)) => {
                places.push(place);
                out.push_str("<place>");
                out.push_str(tail);
            }
            None => out.push_str(token),
        }
        token.clear();
    };
    for c in text.chars() {
        if c.is_whitespace() {
            flush(&mut token, &mut out);
            out.push(c);
        } else {
            token.push(c);
        }
    }
    flush(&mut token, &mut out);
    (out, places)
}

fn place_of(token: &str) -> Option<(Place, &str)> {
    token.find(".tal")?;
    let number_at = |from: usize| -> Option<(usize, usize)> {
        let rest = token.get(from..)?;
        let count = rest.chars().take_while(char::is_ascii_digit).count();
        let value = rest.get(..count)?.parse().ok()?;
        Some((value, from + count))
    };
    let colons: Vec<usize> = token.match_indices(':').map(|(at, _)| at).collect();
    for first in colons.iter().rev() {
        let Some((line, after_line)) = number_at(first + 1) else {
            continue;
        };
        if !token[after_line..].starts_with(':') {
            continue;
        }
        let Some((column, end)) = number_at(after_line + 1) else {
            continue;
        };
        if !token[..*first].contains(".tal") {
            continue;
        }
        let place = Place {
            file: token[..*first].to_string(),
            line,
            column,
        };
        return Some((place, &token[end..]));
    }
    None
}

fn line_of<'a>(files: &'a Files, file: &str, line: usize) -> Option<&'a str> {
    let text = &files.iter().find(|(path, _)| path == file)?.1;
    text.lines().nth(line.checked_sub(1)?)
}

fn expected_text(
    base_text: &str,
    found_places: &[Place],
    form: &TextForm,
    refusal: bool,
) -> String {
    let forward = form.text_of_base(base_text);
    let inside_the_module = found_places
        .first()
        .is_some_and(|place| place.file.starts_with("inner.tal["));
    if form.name == "wrap" && !(refusal && inside_the_module) {
        form.under_instance(&forward, &form.job_prefix)
    } else {
        forward
    }
}

pub fn same(
    base_text: &str,
    form_text: &str,
    base_files: &Files,
    form: &TextForm,
    refusal: bool,
) -> bool {
    let (found, found_places) = split_places(&form.text_of_form(form_text));
    let (expected, expected_places) =
        split_places(&expected_text(base_text, &found_places, form, refusal));
    if expected != found {
        return false;
    }
    if form.moves_text() {
        return true;
    }
    let (_, base_places) = split_places(base_text);
    expected_places.len() == found_places.len()
        && expected_places
            .iter()
            .zip(&found_places)
            .zip(&base_places)
            .all(|((expected, found), base)| {
                let unchanged = line_of(base_files, &base.file, base.line).is_some_and(|line| {
                    line_of(&form.files, &found.file, found.line) == Some(line)
                });
                expected.file == found.file
                    && expected.line == found.line
                    && (!unchanged || expected.column == found.column)
            })
}
