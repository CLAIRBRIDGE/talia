use super::*;

#[derive(Default)]
struct Parses(BTreeMap<(String, String), std::rc::Rc<crate::parser::Module>>);
impl Parses {
    fn get(
        &mut self,
        file: &str,
        source: &str,
    ) -> Result<std::rc::Rc<crate::parser::Module>, FormatError> {
        let key = (file.to_owned(), source.to_owned());
        if let Some(module) = self.0.get(&key) {
            return Ok(module.clone());
        }
        let module = std::rc::Rc::new(
            crate::parser::parse_module(file, source)
                .map_err(|error| FormatError::new(error.to_string()))?,
        );
        self.0.insert(key, module.clone());
        Ok(module)
    }
}

fn rewrite_property_primes(
    file: &str,
    source: &str,
    parses: &mut Parses,
) -> Result<(String, bool), FormatError> {
    let module = parses.get(file, source)?;
    let mut declarations = crate::check::authored_syntax_declarations(&module);
    let rewrites = crate::check::canonicalize_property_primes(&mut declarations)
        .map_err(|error| FormatError::new(error.to_string()))?;
    let changed = !rewrites.is_empty();
    let offsets = crate::source_edits::Offsets::new(source);
    let mut edits = Vec::<(usize, usize, &'static str)>::new();
    for rewrite in rewrites {
        let start = offsets.byte(rewrite.span.start);
        let end = offsets.byte(rewrite.span.end);
        let value_end = offsets.byte(rewrite.value_end);
        for insertion in rewrite.insertions {
            let insertion = offsets.byte(insertion);
            edits.push((insertion, insertion, "'"));
        }

        let prime = if rewrite.remove_trailing {
            let Some(relative_prime) = source[start..end].rfind('\'') else {
                return Err(FormatError::new(format!(
                    "{file}: could not locate the non-canonical prime"
                )));
            };
            let prime = start + relative_prime;
            edits.push((prime, prime + 1, ""));
            prime
        } else {
            end
        };

        let tail = &source[value_end..prime];
        if rewrite.remove_trailing
            && tail
                .chars()
                .all(|character| character.is_whitespace() || character == ')')
        {
            let closing = tail
                .char_indices()
                .filter_map(|(offset, character)| (character == ')').then_some(value_end + offset))
                .collect::<Vec<_>>();
            let mut before = start;
            let mut opening = Vec::new();
            for _ in &closing {
                while before > 0
                    && source[..before]
                        .chars()
                        .next_back()
                        .is_some_and(char::is_whitespace)
                {
                    before -= source[..before].chars().next_back().unwrap().len_utf8();
                }
                if source[..before].ends_with('(') {
                    before -= 1;
                    opening.push(before);
                } else {
                    opening.clear();
                    break;
                }
            }
            if opening.len() == closing.len() {
                edits.extend(opening.into_iter().map(|offset| (offset, offset + 1, "")));
                edits.extend(closing.into_iter().map(|offset| (offset, offset + 1, "")));
            }
        }
    }
    edits.sort_by(|left, right| right.0.cmp(&left.0).then_with(|| right.1.cmp(&left.1)));
    let result = crate::source_edits::apply(source, &edits);
    Ok((result, changed))
}

fn rewrite_warning_syntax(
    file: &str,
    source: &str,
    parses: &mut Parses,
) -> Result<(String, bool), FormatError> {
    let module = parses.get(file, source)?;
    let mut declarations = crate::check::authored_syntax_declarations(&module);
    let precedence = crate::check::precedence_rewrites(&declarations)
        .map_err(|error| FormatError::new(error.to_string()))?;
    let memberships = crate::check::canonicalize_negated_memberships(&mut declarations);
    let changed = !memberships.is_empty() || !precedence.is_empty();
    let offsets = crate::source_edits::Offsets::new(source);
    let mut edits = memberships
        .into_iter()
        .map(|rewrite| {
            (
                offsets.byte(rewrite.span.start),
                offsets.byte(rewrite.span.end),
                rewrite.canonical,
            )
        })
        .collect::<Vec<_>>();
    edits.extend(
        precedence
            .into_iter()
            .flat_map(|rewrite| rewrite.parenthesize)
            .flat_map(|span| {
                let start = offsets.byte(span.start);
                let end = offsets.byte(span.end);
                [(start, start, "(".into()), (end, end, ")".into())]
            }),
    );
    edits.sort_by(|left, right| right.0.cmp(&left.0).then_with(|| right.1.cmp(&left.1)));
    let result = crate::source_edits::apply(source, &edits);
    Ok((result, changed))
}

fn parsed_meaning(file: &str, source: &str, parses: &mut Parses) -> Result<String, FormatError> {
    let mut module = (*parses.get(file, source)?).clone();
    crate::modules::rebase_module_file(&mut module, "format");
    crate::check::canonicalize_warning_syntax(&mut module.declarations)
        .map_err(|error| FormatError::new(error.to_string()))?;
    let debug = crate::stack::grow(|| format!("{module:?}"));
    let mut meaning = String::with_capacity(debug.len());
    let mut rest = debug.as_str();
    while let Some(start) = rest.find("Span { file: \"format\"") {
        meaning.push_str(&rest[..start]);
        let tail = &rest[start..];
        let end = tail
            .find(" }")
            .expect("span debug output ends with a brace");
        rest = &tail[end + 2..];
    }
    meaning.push_str(rest);
    Ok(meaning)
}

fn instance_expression_meaning(
    file: &str,
    source: &str,
    parses: &mut Parses,
) -> Result<Vec<String>, FormatError> {
    let module = parses.get(file, source)?;
    let authored = module.declarations.len();
    let mut declarations = crate::check::authored_syntax_declarations(&module);
    crate::check::canonicalize_warning_syntax(&mut declarations)
        .map_err(|error| FormatError::new(error.to_string()))?;
    Ok(declarations[authored..]
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            crate::ast::DeclKind::Property(_, body) => {
                Some(super::instance_key::instance_key(&body.value))
            }
            _ => None,
        })
        .collect())
}

fn lowered_meaning(file: &str, source: &str, parses: &mut Parses) -> Result<String, FormatError> {
    let declarations = parses.get(file, source)?.declarations.clone();
    let checked =
        crate::check::check(declarations).map_err(|error| FormatError::new(error.to_string()))?;
    let lowered = crate::backend::compile(&checked, "FormatMeaning")
        .map(|compilation| compilation.artifacts.source)
        .map_err(|error| FormatError::new(error.to_string()))?;
    Ok(without_positions(&lowered, file))
}

fn without_positions(lowered: &str, file: &str) -> String {
    let digits = |from: usize| {
        from + lowered[from..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count()
    };
    let needle = format!("{file}:");
    let mut search = 0;
    let mut edits = Vec::new();
    while let Some(relative) = lowered[search..].find(&needle) {
        let start = search + relative;
        let line_start = start + needle.len();
        let line_end = digits(line_start);
        if line_end == line_start || !lowered[line_end..].starts_with(':') {
            search = line_start;
            continue;
        }
        let column_start = line_end + 1;
        let column_end = digits(column_start);
        if column_end == column_start {
            search = column_start;
            continue;
        }
        edits.push((start, column_end, "<source>"));
        search = column_end;
    }
    edits.reverse();
    crate::source_edits::apply(lowered, &edits)
}

pub fn format_checked(file: &str, source: &str) -> Result<String, FormatError> {
    let mut parses = Parses::default();
    let (rewritten, rewrote_primes) = rewrite_property_primes(file, source, &mut parses)?;
    let (rewritten, rewrote_syntax) = rewrite_warning_syntax(file, &rewritten, &mut parses)?;
    let rewrote_warning = rewrote_primes || rewrote_syntax;
    let has_instances = !parses.get(file, source)?.instances.is_empty();
    let original_instances = has_instances
        .then(|| instance_expression_meaning(file, source, &mut parses))
        .transpose()?;
    let large = lex(source)
        .map_err(|error| FormatError::new(format!("{file}: {error}")))?
        .len()
        > 4_096;
    let lowered_before = if (rewrote_warning || large) && !has_instances {
        match lowered_meaning(file, source, &mut parses) {
            Ok(meaning) => Some(meaning),
            Err(_) if !rewrote_warning => None,
            Err(error) => return Err(error),
        }
    } else {
        None
    };
    let lowered = lowered_before.is_some();
    let before = if let Some(meaning) = lowered_before {
        meaning
    } else if rewrote_warning {
        parsed_meaning(file, &rewritten, &mut parses)?
    } else {
        parsed_meaning(file, source, &mut parses)?
    };
    let formatted =
        format_source(&rewritten).map_err(|error| FormatError::new(format!("{file}: {error}")))?;
    let after = if lowered {
        lowered_meaning(file, &formatted, &mut parses)?
    } else {
        parsed_meaning(file, &formatted, &mut parses)?
    };
    if after != before {
        return Err(FormatError::new(format!(
            "{file}: formatting would change the lowered model"
        )));
    }
    if let Some(before) = original_instances
        && instance_expression_meaning(file, &formatted, &mut parses)? != before
    {
        return Err(FormatError::new(format!(
            "{file}: formatting would change the lowered model"
        )));
    }
    Ok(formatted)
}

#[cfg(test)]
mod tests;
