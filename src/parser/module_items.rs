use super::*;

pub(super) fn instance_declaration(
    pair: pest::iterators::Pair<'_, Rule>,
    source: &Source<'_>,
) -> Result<Instance> {
    let span = source.span(pair.as_span());
    let mut parts = pair.into_inner();
    parts.next().expect("inst keyword");
    let name = parts.next().expect("instance name");
    let name_span = source.span(name.as_span());
    let name = name.as_str().to_string();
    let next = parts.next().expect("instance module or index");
    let (index, module) = if next.as_rule() == Rule::instance_index {
        let mut index_parts = next.into_inner();
        let binder = index_parts
            .next()
            .expect("instance index name")
            .as_str()
            .to_string();
        index_parts.next().expect("in keyword");
        let domain = expressions::build(index_parts.next().expect("index domain"), source)?.expr;
        (
            Some((binder, domain)),
            parts.next().expect("instance module").as_str().to_string(),
        )
    } else {
        (None, next.as_str().to_string())
    };
    let mut arguments = Vec::new();
    let mut mappings = Vec::new();
    let mut mapped = false;
    for argument in parts {
        match argument.as_rule() {
            Rule::instance_argument => {
                let mut fields = argument.into_inner();
                let parameter = fields
                    .next()
                    .expect("instance parameter")
                    .as_str()
                    .to_string();
                let value =
                    expressions::build(fields.next().expect("instance value"), source)?.expr;
                arguments.push((parameter, value));
            }
            Rule::instance_mapping => {
                mapped = true;
                for entry in argument.into_inner() {
                    if entry.as_rule() != Rule::instance_mapping_entry {
                        continue;
                    }
                    let mut fields = entry.into_inner();
                    let state = fields.next().expect("mapped state").as_str().to_string();
                    let value =
                        expressions::build(fields.next().expect("mapping value"), source)?.expr;
                    mappings.push((state, value));
                }
            }
            _ => {}
        }
    }
    Ok(Instance {
        name,
        name_span,
        module,
        index,
        arguments,
        mappings,
        mapped,
        span,
    })
}

pub(super) fn use_declaration(
    pair: pest::iterators::Pair<'_, Rule>,
    source: &Source<'_>,
) -> Result<Use> {
    let span = source.span(pair.as_span());
    let mut parts = pair.into_inner();
    parts.next().expect("use keyword");
    let path = parts.next().expect("use path").as_str().to_string();
    let mut namespace = path
        .trim_start_matches("talia:")
        .rsplit('/')
        .next()
        .unwrap()
        .to_string();
    let mut selection = UseSelection::Qualified;
    let mut aliased = false;
    while let Some(part) = parts.next() {
        match part.as_rule() {
            Rule::kw_as => {
                aliased = true;
                namespace = parts.next().expect("alias name").as_str().to_string();
            }
            Rule::use_selection => {
                let selected = part.into_inner().collect::<Vec<_>>();
                selection = if selected.iter().any(|item| item.as_rule() == Rule::star) {
                    UseSelection::All
                } else {
                    UseSelection::Names(
                        selected
                            .into_iter()
                            .filter(|item| item.as_rule() == Rule::name)
                            .map(|item| item.as_str().to_string())
                            .collect(),
                    )
                };
            }
            _ => unreachable!("use part: {:?}", part.as_rule()),
        }
    }
    Ok(Use {
        path,
        namespace,
        aliased,
        selection,
        span,
    })
}
