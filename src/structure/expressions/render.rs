use super::*;

enum Part<'a> {
    Text(&'a str),
    Owned(String),
    Expr(&'a crate::ast::Expr),
    Block(&'a crate::ast::Block),
}
use Part::*;

fn separated<'a>(items: impl IntoIterator<Item = Part<'a>>, output: &mut Vec<Part<'a>>) {
    for (index, item) in items.into_iter().enumerate() {
        if index > 0 {
            output.push(Text(", "));
        }
        output.push(item);
    }
}
fn binders<'a>(values: &'a [crate::ast::Binder], output: &mut Vec<Part<'a>>) {
    for (index, binder) in values.iter().enumerate() {
        if index > 0 {
            output.push(Text(", "));
        }
        output.extend([
            Owned(binder_text(&binder.name, binder.pattern.as_ref())),
            Text(" in "),
            Expr(&binder.domain),
        ]);
    }
}

pub(super) fn render(expression: &crate::ast::Expr) -> String {
    let mut output = String::new();
    let mut stack = vec![Expr(expression)];
    while let Some(part) = stack.pop() {
        let mut next = Vec::new();
        match part {
            Text(text) => {
                output.push_str(text);
                continue;
            }
            Owned(text) => {
                output.push_str(&text);
                continue;
            }
            Block(block) => {
                if block.bindings.is_empty() {
                    next.push(Expr(&block.value));
                } else {
                    next.push(Text("{ "));
                    for (name, value) in &block.bindings {
                        next.extend([
                            Text("let "),
                            Text(name),
                            Text(" = "),
                            Expr(value),
                            Text("; "),
                        ]);
                    }
                    next.extend([Expr(&block.value), Text(" }")]);
                }
            }
            Expr(expression) => match &expression.kind {
                ExprKind::Int(value) | ExprKind::Name(value) => next.push(Text(value)),
                ExprKind::Prime(value) => next.extend([Text(value), Text("'")]),
                ExprKind::Parenthesized(value) => next.extend([Text("("), Expr(value), Text(")")]),
                ExprKind::After(value) => next.extend([Text("("), Expr(value), Text(")'")]),
                ExprKind::Bool(value) => next.push(Text(if *value { "True" } else { "False" })),
                ExprKind::String(value) => {
                    next.extend([Text("\""), Owned(value.replace('"', "\\\"")), Text("\"")])
                }
                ExprKind::Unreachable(value) => next.extend([
                    Text("unreachable(\""),
                    Owned(value.replace('"', "\\\"")),
                    Text("\")"),
                ]),
                ExprKind::Unary(operator, value) => next.extend([Text(operator), Expr(value)]),
                ExprKind::Binary(operator, left, right) => next.extend([
                    Expr(left),
                    Text(" "),
                    Text(operator),
                    Text(" "),
                    Expr(right),
                ]),
                ExprKind::Call(callee, arguments) => {
                    let name = match &callee.unparenthesized().kind {
                        ExprKind::Name(name) if name == "$enabled" => Some("enabled"),
                        ExprKind::Member(namespace, member) => match &namespace
                            .unparenthesized()
                            .kind
                        {
                            ExprKind::Name(name) if name == "set" && member == "of" => Some("set"),
                            ExprKind::Name(name) if name == "list" && member == "of" => {
                                Some("list")
                            }
                            ExprKind::Name(name)
                                if name == "set" && member == "pick" && arguments.len() == 1 =>
                            {
                                Some("pick")
                            }
                            _ => None,
                        },
                        _ => None,
                    };
                    match name {
                        Some("enabled") => next.extend([Text("enabled "), Expr(&arguments[0])]),
                        Some("pick") => {
                            next.push(Text("pick "));
                            let binary = matches!(arguments[0].kind, ExprKind::Binary(..));
                            if binary {
                                next.push(Text("("));
                            }
                            next.push(Expr(&arguments[0]));
                            if binary {
                                next.push(Text(")"));
                            }
                        }
                        other => {
                            let (open, close) = match other {
                                Some("set") => ("{", "}"),
                                Some("list") => ("[", "]"),
                                _ => {
                                    next.push(Expr(callee));
                                    ("(", ")")
                                }
                            };
                            next.push(Text(open));
                            separated(arguments.iter().map(Expr), &mut next);
                            next.push(Text(close));
                        }
                    }
                }
                ExprKind::Tuple(values) => {
                    next.push(Text("("));
                    separated(values.iter().map(Expr), &mut next);
                    next.push(Text(")"));
                }
                ExprKind::Member(value, field) => {
                    next.extend([Expr(value), Text("."), Text(field)])
                }
                ExprKind::Position(value, position) => {
                    next.extend([Expr(value), Text("."), Owned(position.to_string())])
                }
                ExprKind::Index(value, index) => {
                    next.extend([Expr(value), Text("["), Expr(index), Text("]")])
                }
                ExprKind::Slice(value, start, stop) => {
                    next.extend([Expr(value), Text("[")]);
                    if let Some(start) = start {
                        next.push(Expr(start));
                    }
                    next.push(Text(":"));
                    if let Some(stop) = stop {
                        next.push(Expr(stop));
                    }
                    next.push(Text("]"));
                }
                ExprKind::Case(value, arms) if arms.len() == 2 && is_name(&arms[0].0, "True") => {
                    next.extend([
                        Text("if "),
                        Expr(value),
                        Text(" { "),
                        Expr(&arms[0].1.value),
                        Text(" } else { "),
                        Expr(&arms[1].1.value),
                        Text(" }"),
                    ])
                }
                ExprKind::Case(..) => next.push(Text("case ...")),
                ExprKind::Record {
                    constructor,
                    copy,
                    fields,
                } => {
                    next.extend([Text(constructor), Text("(")]);
                    if let Some(copy) = copy {
                        next.extend([Text(".."), Expr(copy)]);
                    }
                    for (index, (name, value, _)) in fields.iter().enumerate() {
                        if index > 0 || copy.is_some() {
                            next.push(Text(", "));
                        }
                        next.push(Text(name));
                        if !matches!(&value.unparenthesized().kind, ExprKind::Name(value_name) if value_name == name)
                        {
                            next.extend([Text(": "), Expr(value)]);
                        }
                    }
                    next.push(Text(")"));
                }
                ExprKind::MapLiteral { entries, .. } => {
                    next.push(Text("{"));
                    for (index, (key, value)) in entries.iter().enumerate() {
                        if index > 0 {
                            next.push(Text(", "));
                        }
                        next.extend([Expr(key), Text(": "), Expr(value)]);
                    }
                    next.push(Text("}"));
                }
                ExprKind::Map {
                    binders: values,
                    value,
                } => {
                    next.push(Text("{"));
                    binders(values, &mut next);
                    next.extend([Text(" |-> "), Block(value), Text("}")]);
                }
                ExprKind::SetFilter {
                    binders: values,
                    predicate,
                }
                | ExprKind::ListFilter {
                    binders: values,
                    predicate,
                } => {
                    let list = matches!(expression.kind, ExprKind::ListFilter { .. });
                    next.push(Text(if list { "[" } else { "{" }));
                    binders(values, &mut next);
                    next.extend([
                        Text(" | "),
                        Block(predicate),
                        Text(if list { "]" } else { "}" }),
                    ]);
                }
                ExprKind::SetMap {
                    binders: values,
                    value,
                    predicate,
                }
                | ExprKind::ListMap {
                    binders: values,
                    value,
                    predicate,
                } => {
                    let list = matches!(expression.kind, ExprKind::ListMap { .. });
                    next.extend([
                        Text(if list { "[" } else { "{" }),
                        Expr(value),
                        Text(" for "),
                    ]);
                    binders(values, &mut next);
                    if let Some(predicate) = predicate {
                        next.extend([Text(" | "), Block(predicate)]);
                    }
                    next.push(Text(if list { "]" } else { "}" }));
                }
                ExprKind::Quant {
                    universal,
                    binder,
                    pattern,
                    domain,
                    value,
                    ..
                } => next.extend([
                    Text(if *universal { "all(" } else { "any(" }),
                    Owned(binder_text(binder, pattern.as_ref())),
                    Text(" in "),
                    Expr(domain),
                    Text(" | "),
                    Block(value),
                    Text(")"),
                ]),
                ExprKind::Temporal(operator, body) => {
                    next.extend([Text(operator), Text(" { "), Block(body), Text(" }")])
                }
                ExprKind::Lambda(parameters, _, body) => {
                    if let Some(helper) = crate::modules::lifted_function(body) {
                        next.push(Expr(helper));
                    } else {
                        next.push(Text("fn("));
                        separated(parameters.iter().map(|p| Text(&p.name)), &mut next);
                        next.extend([Text(") { "), Block(body), Text(" }")]);
                    }
                }
            },
        }
        stack.extend(next.into_iter().rev());
    }
    output
}
