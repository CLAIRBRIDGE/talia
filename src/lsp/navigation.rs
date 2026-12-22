use super::*;

pub(super) fn target_at(analysis: &Analysis, source: &SourceFile, token: &Token) -> Option<Target> {
    let key = (
        source.key.clone(),
        token.start,
        token.end,
        token.text.clone(),
    );
    if let Some(target) = analysis.lookup.targets.borrow().get(&key) {
        return target.clone();
    }
    let target = target_at_uncached(analysis, source, token);
    analysis
        .lookup
        .targets
        .borrow_mut()
        .insert(key, target.clone());
    target
}

fn target_at_uncached(analysis: &Analysis, source: &SourceFile, token: &Token) -> Option<Target> {
    let source_token = |name: &str, token: &str| {
        analysis
            .checked
            .names
            .short(name)
            .rsplit('.')
            .next()
            .is_some_and(|candidate| candidate == token)
    };
    if !source.index().is_code(source.index().byte(token.start)) {
        return None;
    }
    let token_byte = source.index().byte(token.start);
    let line_start = source.index().line_start(token_byte);
    if source.text[line_start..token_byte]
        .trim_end()
        .ends_with("enabled")
        && let Some((index, _)) = analysis
            .model
            .symbols
            .iter()
            .enumerate()
            .find(|(_, symbol)| {
                matches!(symbol.kind, SymbolKind::Action | SymbolKind::Branch)
                    && analysis.checked.names.short(&symbol.source_name) == token.text
            })
    {
        return Some(Target::Symbol(SymbolId(index)));
    }
    if LANGUAGE_KEYWORDS.contains(&token.text.as_str())
        && !matches!(token.text.as_str(), "state" | "init" | "step")
    {
        return None;
    }
    for &index in analysis
        .lookup
        .declarations
        .get(token.text.as_str())
        .into_iter()
        .flatten()
    {
        let declaration = &analysis.checked.declarations[index];
        if declaration.span.file == source.key
            && source_token(&declaration.name, &token.text)
            && declaration_token(declaration, source)
                .is_some_and(|candidate| ranges_overlap(&candidate, token))
        {
            return Some(Target::Symbol(SymbolId(index)));
        }
    }
    for &index in analysis
        .lookup
        .locals
        .get(token.text.as_str())
        .into_iter()
        .flatten()
    {
        let symbol = &analysis.model.symbols[index];
        if symbol.kind == SymbolKind::Local
            && source_token(&symbol.source_name, &token.text)
            && symbol.origin.file == source.key
            && span_contains(&symbol.origin, token)
        {
            return Some(Target::Symbol(SymbolId(index)));
        }
    }
    if let Some(index) = analysis
        .lookup
        .expressions
        .get(source.key.as_str())
        .and_then(|names| names.get(token.text.as_str()))
        .and_then(|spans| spans.first_containing(token.start, token.end))
    {
        let expression = &analysis.model.expressions[index];
        match &expression.kind {
            ExprKind::Name(symbol) | ExprKind::Call(symbol, _)
                if source_token(&analysis.model.symbol(*symbol).source_name, &token.text) =>
            {
                return Some(Target::Symbol(*symbol));
            }
            ExprKind::Literal(Literal::Enum { owner, variant }) if variant == &token.text => {
                return Some(Target::Constructor(*owner, variant.clone()));
            }
            ExprKind::Field(record, field) if field == &token.text => {
                let ValueType::Record(owner) = analysis.model.expression(*record).ty else {
                    unreachable!("the occurrence index includes only record fields");
                };
                return Some(Target::Field(owner, field.clone()));
            }
            _ => {}
        }
    }
    for &index in analysis
        .lookup
        .actions
        .get(token.text.as_str())
        .into_iter()
        .flatten()
    {
        let action = &analysis.model.actions[index];
        if action.origin.file == source.key
            && span_contains(&action.origin, token)
            && let ActionKind::Invoke(symbol, _) = action.kind
            && source_token(&analysis.model.symbol(symbol).source_name, &token.text)
        {
            return Some(Target::Symbol(symbol));
        }
    }
    if let Some(target) = let_binding(analysis, source, token) {
        return Some(target);
    }
    if let Some(symbol) = enclosing_local(analysis, source, token) {
        return Some(Target::Symbol(symbol));
    }
    if let Some((_, owner)) = analysis
        .checked
        .constructors
        .iter()
        .find(|(name, _)| analysis.checked.names.short(name) == token.text)
    {
        let symbol = analysis
            .model
            .source_declarations
            .iter()
            .copied()
            .find(|symbol| analysis.model.symbol(*symbol).source_name == *owner)?;
        let variant = analysis
            .checked
            .constructors
            .keys()
            .find(|name| analysis.checked.names.short(name) == token.text)?;
        return Some(Target::Constructor(symbol, variant.clone()));
    }
    analysis
        .model
        .source_declarations
        .iter()
        .copied()
        .find(|symbol| source_token(&analysis.model.symbol(*symbol).source_name, &token.text))
        .map(Target::Symbol)
}

pub(super) fn global_target(analysis: &Analysis, token: &Token) -> Option<Target> {
    let source_token = |name: &str, token: &str| {
        analysis
            .checked
            .names
            .short(name)
            .rsplit('.')
            .next()
            .is_some_and(|candidate| candidate == token)
    };
    if let Some((variant, owner)) = analysis
        .checked
        .constructors
        .iter()
        .find(|(name, _)| analysis.checked.names.short(name) == token.text)
    {
        let owner = analysis
            .model
            .source_declarations
            .iter()
            .copied()
            .find(|symbol| analysis.model.symbol(*symbol).source_name == *owner)?;
        return Some(Target::Constructor(owner, variant.clone()));
    }
    analysis
        .model
        .source_declarations
        .iter()
        .copied()
        .find(|symbol| source_token(&analysis.model.symbol(*symbol).source_name, &token.text))
        .map(Target::Symbol)
}

pub(super) fn let_binding(
    analysis: &Analysis,
    source: &SourceFile,
    token: &Token,
) -> Option<Target> {
    let declaration_start = analysis
        .checked
        .declarations
        .iter()
        .filter(|declaration| declaration.span.file == source.key)
        .map(|declaration| declaration.span.start)
        .filter(|start| *start <= token.start)
        .max()?;
    let text = &source.text;
    let from = utf16_to_byte(text, declaration_start);
    let limit = utf16_to_byte(text, token.start);
    let bytes = text.as_bytes();
    let (mut found, mut at) = (None, from);
    while let Some(relative) = text[at..].find("let") {
        let keyword = at + relative;
        at = keyword + 3;
        let name_start =
            keyword + 3 + (text[keyword + 3..].len() - text[keyword + 3..].trim_start().len());
        if name_start > limit {
            break;
        }
        let name_end = name_start + token.text.len();
        if (keyword > 0 && is_word(bytes[keyword - 1]))
            || name_start == keyword + 3
            || !text[name_start..].starts_with(&token.text)
            || bytes.get(name_end).is_some_and(|byte| is_word(*byte))
            || !is_code_byte(text, keyword)
        {
            continue;
        }
        let rest = text[name_end..].trim_start();
        if rest.starts_with('=') && !rest.starts_with("==") {
            found = Some((name_start, name_end, text.len() - rest.len() + 1));
        }
    }
    let (name_start, name_end, equals) = found?;
    let value = equals + (text[equals..].len() - text[equals..].trim_start().len());
    let value = byte_to_utf16(text, value);
    let ty = analysis
        .model
        .expressions
        .iter()
        .filter(|expression| {
            expression.origin.file == source.key && expression.origin.start == value
        })
        .max_by_key(|expression| expression.origin.end)?
        .ty
        .clone();
    Some(Target::Let(
        token.text.clone(),
        byte_to_utf16(text, name_start),
        byte_to_utf16(text, name_end),
        ty,
    ))
}

pub(super) fn enclosing_local(
    analysis: &Analysis,
    source: &SourceFile,
    token: &Token,
) -> Option<SymbolId> {
    let declaration_start = analysis
        .checked
        .declarations
        .iter()
        .filter(|declaration| declaration.span.file == source.key)
        .map(|declaration| declaration.span.start)
        .filter(|start| *start <= token.start)
        .max()?;
    analysis
        .model
        .symbols
        .iter()
        .enumerate()
        .filter(|(_, symbol)| {
            symbol.kind == SymbolKind::Local
                && symbol.source_name == token.text
                && symbol.origin.file == source.key
                && declaration_start <= symbol.origin.start
                && symbol.origin.end <= token.start
        })
        .max_by_key(|(_, symbol)| symbol.origin.start)
        .map(|(index, _)| SymbolId(index))
}

pub(super) fn span_contains(span: &Span, token: &Token) -> bool {
    span.start <= token.start && token.end <= span.end
}

pub(super) fn ranges_overlap(left: &Token, right: &Token) -> bool {
    left.start < right.end && right.start < left.end
}

pub(super) fn definition_token<'a>(
    analysis: &'a Analysis,
    target: &Target,
) -> Option<(&'a SourceFile, Token)> {
    let source_for = |file: &str| {
        analysis.sources.get(file).or_else(|| {
            file.split_once('[').and_then(|(authored, _)| {
                analysis.sources.get(authored).or_else(|| {
                    analysis
                        .sources
                        .iter()
                        .find(|(key, _)| {
                            key.ends_with(&format!("/{authored}"))
                                || key.ends_with(&format!("\\{authored}"))
                        })
                        .map(|(_, source)| source)
                })
            })
        })
    };
    match target {
        Target::Symbol(symbol) => {
            let info = analysis.model.symbol(*symbol);
            let source = source_for(&info.origin.file)?;
            if let Some(declaration) = source_declaration(analysis, info) {
                Some((source, declaration_token(declaration, source)?))
            } else {
                Some((
                    source,
                    Token {
                        text: info.source_name.clone(),
                        start: info.origin.start,
                        end: info.origin.end,
                    },
                ))
            }
        }
        Target::Let(..) => None,
        Target::Constructor(owner, variant) => {
            let info = analysis.model.symbol(*owner);
            let source = source_for(&info.origin.file)?;
            let declaration = source_declaration(analysis, info)?;
            let name = declaration_token(declaration, source)?;
            Some((
                source,
                find_word(source, analysis.checked.names.short(variant), name.end)?,
            ))
        }
        Target::Field(owner, field) => {
            let info = analysis.model.symbol(*owner);
            let source = source_for(&info.origin.file)?;
            let declaration = source_declaration(analysis, info)?;
            let name = declaration_token(declaration, source)?;
            Some((source, find_word(source, field, name.end)?))
        }
    }
}

pub(super) fn source_declaration<'a>(
    analysis: &'a Analysis,
    symbol: &crate::backend::core::Symbol,
) -> Option<&'a Decl> {
    analysis
        .lookup
        .declaration_origins
        .get(&(symbol.source_name.clone(), symbol.origin.file.clone()))
        .map(|index| &analysis.checked.declarations[*index])
}

#[derive(Default)]
pub(super) struct Lookup {
    declarations: BTreeMap<String, Vec<usize>>,
    locals: BTreeMap<String, Vec<usize>>,
    expressions: BTreeMap<String, BTreeMap<String, super::occurrences::SpanIndex>>,
    targets: std::cell::RefCell<BTreeMap<(String, usize, usize, String), Option<Target>>>,
    actions: BTreeMap<String, Vec<usize>>,
    declaration_origins: BTreeMap<(String, String), usize>,
}
impl Lookup {
    pub(super) fn new(checked: &Checked, model: &Model) -> Self {
        let mut result = Self::default();
        let short = |name: &str| {
            checked
                .names
                .short(name)
                .rsplit('.')
                .next()
                .unwrap()
                .to_owned()
        };
        for (index, declaration) in checked.declarations.iter().enumerate() {
            result
                .declarations
                .entry(short(&declaration.name))
                .or_default()
                .push(index);
            result
                .declaration_origins
                .entry((declaration.name.clone(), declaration.span.file.clone()))
                .or_insert(index);
        }
        for (index, symbol) in model.symbols.iter().enumerate() {
            if symbol.kind == SymbolKind::Local {
                result
                    .locals
                    .entry(short(&symbol.source_name))
                    .or_default()
                    .push(index);
            }
        }
        let mut occurrences: BTreeMap<String, BTreeMap<String, Vec<(usize, usize, usize)>>> =
            BTreeMap::new();
        for (index, expression) in model.expressions.iter().enumerate() {
            let name = match &expression.kind {
                ExprKind::Name(symbol) | ExprKind::Call(symbol, _) => {
                    short(&model.symbol(*symbol).source_name)
                }
                ExprKind::Literal(Literal::Enum { variant, .. }) => variant.clone(),
                ExprKind::Field(record, field)
                    if matches!(model.expression(*record).ty, ValueType::Record(_)) =>
                {
                    field.clone()
                }
                _ => continue,
            };
            occurrences
                .entry(expression.origin.file.clone())
                .or_default()
                .entry(name)
                .or_default()
                .push((expression.origin.start, expression.origin.end, index));
        }
        result.expressions = occurrences
            .into_iter()
            .map(|(file, names)| {
                (
                    file,
                    names
                        .into_iter()
                        .map(|(name, spans)| (name, super::occurrences::SpanIndex::new(spans)))
                        .collect(),
                )
            })
            .collect();
        for (index, action) in model.actions.iter().enumerate() {
            if let ActionKind::Invoke(symbol, _) = action.kind {
                result
                    .actions
                    .entry(short(&model.symbol(symbol).source_name))
                    .or_default()
                    .push(index);
            }
        }
        result
    }
}
