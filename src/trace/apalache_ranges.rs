use super::*;

const APALACHE_TEXT: &str = "Expected a constant integer range";

pub(super) fn refusal(
    classified: (Actual, Option<String>),
    build: &Build,
) -> (Actual, Option<String>) {
    let (actual, error) = classified;
    let error = error.map(|line| {
        if !line.contains(APALACHE_TEXT) {
            return line;
        }
        let places = places(&line, build);
        let form = "not supported on the Apalache engine yet: a range whose bound is not a constant, in a form where Apalache builds the set";
        match places.as_slice() {
            [] => format!("{form} ({})", line.trim()),
            [first, others @ ..] => {
                let mut text = format!(
                    "Talia {}:{}:{}: {form}",
                    crate::artifact::diagnostic_text(&first.file),
                    first.line,
                    first.column
                );
                if !others.is_empty() {
                    let others = others
                        .iter()
                        .map(|place| format!("{}:{}", place.line, place.column))
                        .collect::<Vec<_>>()
                        .join(", ");
                    text.push_str(&format!(
                        "; Apalache names a formula with more such ranges, at {others}"
                    ));
                }
                text
            }
        }
    });
    (actual, error)
}

fn places<'a>(line: &str, build: &'a Build) -> Vec<&'a Span> {
    let Some([first_line, first_column, last_line, last_column]) = position(line, build) else {
        return Vec::new();
    };
    let mut formula = String::new();
    for (index, source) in build
        .source
        .lines()
        .enumerate()
        .skip(first_line - 1)
        .take(last_line - first_line + 1)
    {
        let from = if index + 1 == first_line {
            first_column - 1
        } else {
            0
        };
        let to = if index + 1 == last_line {
            last_column
        } else {
            usize::MAX
        };
        formula.extend(
            source
                .chars()
                .take(to)
                .skip(from)
                .filter(|character| !character.is_whitespace()),
        );
    }
    let exact = build.ranges.iter().any(|(text, _)| *text == formula);
    let mut places: Vec<&Span> = Vec::new();
    for (text, place) in &build.ranges {
        let named = if exact {
            *text == formula
        } else {
            holds(&formula, text)
        };
        if named
            && !places
                .iter()
                .any(|known| (known.line, known.column) == (place.line, place.column))
        {
            places.push(place);
        }
    }
    if places.len() > 1 {
        let inside = places
            .iter()
            .copied()
            .filter(|place| in_declaration(place, first_line, build))
            .collect::<Vec<_>>();
        if !inside.is_empty() {
            places = inside;
        }
    }
    places
}

fn in_declaration(place: &Span, generated: usize, build: &Build) -> bool {
    let Some((_, _, declaration)) = build
        .mappings
        .iter()
        .filter(|(line, _, _)| *line <= generated)
        .max_by_key(|(line, _, _)| *line)
    else {
        return false;
    };
    let next = build
        .declarations
        .iter()
        .map(|(_, _, span)| span)
        .filter(|span| span.file == declaration.file && span.start > declaration.start)
        .map(|span| span.start)
        .min()
        .unwrap_or(usize::MAX);
    place.file == declaration.file && (declaration.start..next).contains(&place.start)
}

fn holds(formula: &str, range: &str) -> bool {
    let word = |character: char| character.is_alphanumeric() || character == '_';
    formula.match_indices(range).any(|(at, _)| {
        !formula[..at].chars().next_back().is_some_and(word)
            && !formula[at + range.len()..].chars().next().is_some_and(word)
    })
}

fn position(line: &str, build: &Build) -> Option<[usize; 4]> {
    let file = format!("{}.tla:", build.module);
    let position = &line[line.find(&file)? + file.len()..];
    let (first, rest) = position.split_once('-')?;
    let mut last = rest.splitn(3, ':');
    let (first_line, first_column) = first.split_once(':')?;
    let numbers = [
        first_line.parse::<usize>().ok()?,
        first_column.parse::<usize>().ok()?,
        last.next()?.parse::<usize>().ok()?,
        last.next()?.parse::<usize>().ok()?,
    ];
    (numbers[0] > 0 && numbers[1] > 0 && numbers[2] >= numbers[0]).then_some(numbers)
}
