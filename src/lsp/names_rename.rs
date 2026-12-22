mod collect;
use collect::{
    collect_declaration, collect_expression, collect_parameters, plan_pascal, plan_snake,
};

use crate::{
    ast::{Block, Decl, DeclKind, Expr, ExprKind, Param, Pattern, Span, Stmt, StmtKind},
    check::{pascal_case, snake_case, to_pascal_case, to_snake_case},
    modules::Project,
    parser,
};
use std::collections::BTreeMap;

#[derive(Clone)]
struct Rename {
    replacement: String,
    span: Span,
}

pub(super) fn project(project: &Project) -> Result<BTreeMap<String, String>, String> {
    let mut renames = BTreeMap::<String, Rename>::new();
    for source in &project.sources {
        let module =
            parser::parse_module(&source.name, &source.text).map_err(|error| error.to_string())?;
        collect_module(&module.declarations, &module.instances, &mut renames)?;
    }
    let replacements = renames
        .iter()
        .map(|(name, rename)| (name.as_str(), rename.replacement.as_str()))
        .collect::<BTreeMap<_, _>>();
    let mut renamed = BTreeMap::new();
    for source in &project.sources {
        if source.builtin {
            continue;
        }
        let text = rewrite_identifiers(&source.text, &replacements);
        if text != source.text {
            renamed.insert(source.name.clone(), text);
        }
    }
    Ok(renamed)
}

fn collect_module(
    declarations: &[Decl],
    instances: &[parser::Instance],
    renames: &mut BTreeMap<String, Rename>,
) -> Result<(), String> {
    let mut top_level = BTreeMap::<String, Span>::new();
    for declaration in declarations {
        top_level.insert(declaration.name.clone(), declaration.name_span.clone());
        match &declaration.kind {
            DeclKind::Enum(constructors) => {
                for constructor in constructors {
                    top_level.insert(constructor.clone(), declaration.span.clone());
                }
            }
            DeclKind::Record { constructor, .. } => {
                top_level.insert(constructor.clone(), declaration.span.clone());
            }
            DeclKind::Message(constructors) => {
                for constructor in constructors {
                    top_level.insert(constructor.name.clone(), constructor.span.clone());
                }
            }
            _ => {}
        }
    }
    for instance in instances {
        top_level.insert(instance.name.clone(), instance.name_span.clone());
    }

    let mut planned = Vec::new();
    for declaration in declarations {
        match &declaration.kind {
            DeclKind::Enum(constructors) => {
                plan_pascal(&declaration.name, &declaration.name_span, &mut planned);
                for constructor in constructors {
                    plan_pascal(constructor, &declaration.span, &mut planned);
                }
            }
            DeclKind::Record {
                constructor,
                fields,
            } => {
                plan_pascal(&declaration.name, &declaration.name_span, &mut planned);
                plan_pascal(constructor, &declaration.span, &mut planned);
                collect_parameters(fields, &mut planned);
            }
            DeclKind::Message(constructors) => {
                plan_pascal(&declaration.name, &declaration.name_span, &mut planned);
                for constructor in constructors {
                    plan_pascal(&constructor.name, &constructor.span, &mut planned);
                    collect_parameters(&constructor.fields, &mut planned);
                }
            }
            DeclKind::Init(_) | DeclKind::Step(_) => {}
            _ => plan_snake(&declaration.name, &declaration.name_span, &mut planned),
        }
        collect_declaration(declaration, &mut planned);
    }
    for instance in instances {
        plan_snake(&instance.name, &instance.name_span, &mut planned);
        if let Some((binder, domain)) = &instance.index {
            plan_snake(binder, &domain.span, &mut planned);
            collect_expression(domain, &mut planned);
        }
        for (_, value) in &instance.arguments {
            collect_expression(value, &mut planned);
        }
    }

    for (old, replacement, span) in planned {
        if let Some(other) = top_level.get(&replacement)
            && replacement != old
        {
            return Err(format!(
                "{}:{}:{}: cannot rename {old} to {replacement}: {old} is declared here and {replacement} is declared at {}:{}:{}",
                span.file, span.line, span.column, other.file, other.line, other.column
            ));
        }
        match renames.get(&old) {
            Some(existing) if existing.replacement != replacement => {
                return Err(format!(
                    "{}:{}:{}: cannot consistently rename {old}; it also names a declaration at {}:{}:{}",
                    span.file,
                    span.line,
                    span.column,
                    existing.span.file,
                    existing.span.line,
                    existing.span.column
                ));
            }
            Some(_) => {}
            None => {
                renames.insert(old, Rename { replacement, span });
            }
        }
    }
    Ok(())
}

fn rewrite_identifiers(source: &str, replacements: &BTreeMap<&str, &str>) -> String {
    let bytes = source.as_bytes();
    let mut output = String::with_capacity(source.len());
    let mut copied = 0;
    let mut at = 0;
    let mut quoted = false;
    let mut escaped = false;
    let mut comment = false;
    while at < bytes.len() {
        if comment {
            if bytes[at] == b'\n' {
                comment = false;
            }
            at += 1;
        } else if quoted {
            if escaped {
                escaped = false;
            } else if bytes[at] == b'\\' {
                escaped = true;
            } else if bytes[at] == b'"' {
                quoted = false;
            }
            at += 1;
        } else if bytes[at] == b'"' {
            quoted = true;
            at += 1;
        } else if bytes[at] == b'#' {
            comment = true;
            at += 1;
        } else if bytes[at].is_ascii_alphabetic() || bytes[at] == b'_' {
            let start = at;
            at += 1;
            while at < bytes.len() && (bytes[at].is_ascii_alphanumeric() || bytes[at] == b'_') {
                at += 1;
            }
            let word = &source[start..at];
            if let Some(replacement) = replacements.get(word) {
                output.push_str(&source[copied..start]);
                output.push_str(replacement);
                copied = at;
            }
        } else {
            at += 1;
        }
    }
    output.push_str(&source[copied..]);
    output
}

#[cfg(test)]
mod tests;
