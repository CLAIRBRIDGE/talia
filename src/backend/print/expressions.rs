use super::*;

impl Printer<'_> {
    pub(super) fn symbol(&self, id: SymbolId) -> Doc {
        text(self.module.name(id))
    }

    pub(super) fn list(&self, ids: &[Id], separator: &str) -> Doc {
        intersperse_balanced(
            ids.iter().map(|id| self.expr(*id)),
            text(separator).append(RcDoc::line()),
        )
        .group()
    }

    pub(super) fn set_map(
        &self,
        binders: &[(SymbolId, Id)],
        value: Id,
        predicate: Option<Id>,
    ) -> Doc {
        let (binder, domain) = binders.last().expect("set image binder");
        let domain = if let Some(predicate) = predicate {
            text("{")
                .append(self.symbol(*binder))
                .append(" \\in ")
                .append(self.expr(*domain))
                .append(" : ")
                .append(self.expr(predicate))
                .append("}")
        } else {
            self.expr(*domain)
        };
        let mut image = text("{")
            .append(self.expr(value))
            .append(" : ")
            .append(self.symbol(*binder))
            .append(" \\in ")
            .append(domain)
            .append("}");
        for (binder, domain) in binders[..binders.len() - 1].iter().rev() {
            image = text("UNION {")
                .append(image)
                .append(" : ")
                .append(self.symbol(*binder))
                .append(" \\in ")
                .append(self.expr(*domain))
                .append("}");
        }
        image
    }

    pub(super) fn expr(&self, id: Id) -> Doc {
        crate::stack::maybe_grow(|| self.expr_inner(id))
    }

    pub(super) fn expr_inner(&self, id: Id) -> Doc {
        match &self.module.expressions[id.0].kind {
            Kind::Literal(Literal::Int(v)) => text(v.clone()),
            Kind::Literal(Literal::Bool(v)) => text(if *v { "TRUE" } else { "FALSE" }),
            Kind::Literal(Literal::String(v)) => text(quote(v)),
            Kind::Name(s) => self.symbol(*s),
            Kind::Prime(s) => self.symbol(*s).append("'"),
            Kind::After(value) => parens(self.expr(*value)).append("'"),
            Kind::Builtin(b) => text(match b {
                Builtin::Int => "Int",
                Builtin::Boolean => "BOOLEAN",
                Builtin::String => "STRING",
                Builtin::Assert => "Assert",
                Builtin::Cardinality => "Cardinality",
                Builtin::Append => "Append",
                Builtin::Head => "Head",
                Builtin::Tail => "Tail",
                Builtin::Len => "Len",
                Builtin::Seq => "Seq",
                Builtin::SubSeq => "SubSeq",
                Builtin::SelectSeq => "SelectSeq",
                Builtin::Variant => "Variant",
                Builtin::VariantTag => "VariantTag",
                Builtin::VariantGetUnsafe => "VariantGetUnsafe",
                Builtin::MkSeq => "MkSeq",
                Builtin::FoldFunctionOnSet => "FoldFunctionOnSet",
                Builtin::Plus => "+",
                Builtin::ApaFoldSet => "ApaFoldSet",
                Builtin::ApaFoldSeqLeft => "ApaFoldSeqLeft",
                Builtin::Permutations => "Permutations",
                Builtin::SortSeq => "SortSeq",
            }),
            Kind::Unary(op, v) => {
                let op = match op {
                    Unary::Not => "~",
                    Unary::Neg => "-",
                    Unary::Always => "[]",
                    Unary::Eventually => "<>",
                    Unary::Domain => "DOMAIN ",
                    Unary::Unchanged => "UNCHANGED ",
                    Unary::PowerSet => "SUBSET ",
                    Unary::BigUnion => "UNION ",
                };
                parens(text(op).append(self.expr(*v)))
            }
            Kind::Binary(op, a, b) => {
                let op = match op {
                    Binary::Add => "+",
                    Binary::Sub => "-",
                    Binary::Mul => "*",
                    Binary::Div => "\\div",
                    Binary::Mod => "%",
                    Binary::Pow => "^",
                    Binary::Less => "<",
                    Binary::Greater => ">",
                    Binary::LessEqual => "<=",
                    Binary::GreaterEqual => ">=",
                    Binary::Equal => "=",
                    Binary::NotEqual => "#",
                    Binary::Implies => "=>",
                    Binary::Range => "..",
                    Binary::In => "\\in",
                    Binary::NotIn => "\\notin",
                    Binary::Union => "\\cup",
                    Binary::Intersect => "\\cap",
                    Binary::Difference => "\\",
                    Binary::SubsetEq => "\\subseteq",
                    Binary::Concat => "\\o",
                    Binary::Override => "@@",
                };
                parens(
                    self.expr(*a)
                        .append(" ")
                        .append(op)
                        .append(RcDoc::line())
                        .append(self.expr(*b)),
                )
                .group()
            }
            Kind::And(v) => {
                if v.is_empty() {
                    text("TRUE")
                } else {
                    parens(self.list(v, " /\\"))
                }
            }
            Kind::Or(v) => {
                if v.is_empty() {
                    text("FALSE")
                } else {
                    parens(self.list(v, " \\/"))
                }
            }
            Kind::Tuple(v) => text("<<").append(self.list(v, ",")).append(">>"),
            Kind::Record(fields) => text("[")
                .append(intersperse_balanced(
                    fields.iter().map(|(name, value)| {
                        text(name.clone()).append(" |-> ").append(self.expr(*value))
                    }),
                    text(",").append(RcDoc::line()),
                ))
                .append("]")
                .group(),
            Kind::Except { source, fields } => text("[")
                .append(self.expr(*source))
                .append(" EXCEPT ")
                .append(intersperse_balanced(
                    fields.iter().map(|(name, value)| {
                        text("!.")
                            .append(name.clone())
                            .append(" = ")
                            .append(self.expr(*value))
                    }),
                    text(",").append(RcDoc::line()),
                ))
                .append("]")
                .group(),
            Kind::FunctionExcept { source, entries } => text("[")
                .append(self.expr(*source))
                .append(" EXCEPT ")
                .append(RcDoc::intersperse(
                    entries.iter().map(|(keys, value)| {
                        text("!")
                            .append(keys.iter().fold(RcDoc::nil(), |doc, key| {
                                doc.append("[").append(self.expr(*key)).append("]")
                            }))
                            .append(" = ")
                            .append(self.expr(*value))
                    }),
                    text(",").append(RcDoc::line()),
                ))
                .append("]")
                .group(),
            Kind::Set(v) => text("{").append(self.list(v, ",")).append("}"),
            Kind::FunctionLiteral(entries) => parens(intersperse_balanced(
                entries
                    .iter()
                    .map(|(key, value)| self.expr(*key).append(" :> ").append(self.expr(*value))),
                text(" @@ "),
            )),
            Kind::RecordSet(fields) => text("[")
                .append(intersperse_balanced(
                    fields.iter().map(|(name, value)| {
                        text(name.clone()).append(": ").append(self.expr(*value))
                    }),
                    text(",").append(RcDoc::line()),
                ))
                .append("]")
                .group(),
            Kind::FunctionSet { domain, range } => text("[")
                .append(self.expr(*domain))
                .append(" -> ")
                .append(self.expr(*range))
                .append("]"),
            Kind::Lambda { parameters, body } => text("LAMBDA ")
                .append(intersperse_balanced(
                    parameters.iter().map(|parameter| self.symbol(*parameter)),
                    text(", "),
                ))
                .append(": ")
                .append(self.expr(*body)),
            Kind::Call(f, args) => {
                let function = if matches!(self.module.expressions[f.0].kind, Kind::Lambda { .. }) {
                    parens(self.expr(*f))
                } else {
                    self.expr(*f)
                };
                if args.is_empty() {
                    function
                } else {
                    function
                        .append("(")
                        .append(self.list(args, ","))
                        .append(")")
                }
            }
            Kind::Enabled(action) => text("ENABLED ").append(self.expr(*action)),
            Kind::If { condition, yes, no } => parens(
                text("IF ")
                    .append(self.expr(*condition))
                    .append(RcDoc::line())
                    .append("THEN ")
                    .append(self.expr(*yes))
                    .append(RcDoc::line())
                    .append("ELSE ")
                    .append(self.expr(*no)),
            )
            .nest(2)
            .group(),
            Kind::Index(m, k) => {
                let map = if matches!(self.module.expressions[m.0].kind, Kind::Prime(_)) {
                    self.expr(*m)
                } else {
                    parens(self.expr(*m))
                };
                map.append("[").append(self.expr(*k)).append("]")
            }
            Kind::Field(record, field) => {
                parens(self.expr(*record)).append(".").append(field.clone())
            }
            Kind::Map { binders, value } => text("[")
                .append(intersperse_balanced(
                    binders.iter().map(|(binder, domain)| {
                        self.symbol(*binder)
                            .append(" \\in ")
                            .append(self.expr(*domain))
                    }),
                    text(",").append(RcDoc::line()),
                ))
                .append(" |-> ")
                .append(self.expr(*value))
                .append("]")
                .group(),
            Kind::SetFilter {
                binder,
                domain,
                predicate,
            } => text("{")
                .append(self.symbol(*binder))
                .append(" \\in ")
                .append(self.expr(*domain))
                .append(" : ")
                .append(self.expr(*predicate))
                .append("}"),
            Kind::SetMapCartesian { binders, value } => text("{")
                .append(self.expr(*value))
                .append(" : ")
                .append(intersperse_balanced(
                    binders.iter().map(|(binder, domain)| {
                        self.symbol(*binder)
                            .append(" \\in ")
                            .append(self.expr(*domain))
                    }),
                    text(",").append(RcDoc::line()),
                ))
                .append("}")
                .group(),
            Kind::SetMap {
                binders,
                value,
                predicate,
            } => self.set_map(binders, *value, *predicate),
            Kind::Quant {
                universal,
                binder,
                domain,
                value,
            } => parens(
                text(if *universal { "\\A " } else { "\\E " })
                    .append(self.symbol(*binder))
                    .append(" \\in ")
                    .append(self.expr(*domain))
                    .append(": ")
                    .append(self.expr(*value)),
            ),
            Kind::Choose {
                binder,
                domain,
                predicate,
            } => parens(
                text("CHOOSE ")
                    .append(self.symbol(*binder))
                    .append(" \\in ")
                    .append(self.expr(*domain))
                    .append(": ")
                    .append(self.expr(*predicate)),
            ),
            Kind::Case(arms) => {
                let docs = arms.iter().map(|(condition, value)| {
                    condition
                        .map(|c| self.expr(c))
                        .unwrap_or_else(|| text("OTHER"))
                        .append(" -> ")
                        .append(self.expr(*value))
                });
                parens(text("CASE ").append(intersperse_balanced(
                    docs,
                    text(" []").append(RcDoc::line()),
                )))
                .group()
            }
            Kind::Let { bindings, value } => parens(
                text("LET ")
                    .append(intersperse_balanced(
                        bindings.iter().map(|(symbol, value)| {
                            self.symbol(*symbol)
                                .append(" == ")
                                .append(self.expr(*value))
                        }),
                        RcDoc::line(),
                    ))
                    .append(RcDoc::line())
                    .append("IN ")
                    .append(self.expr(*value)),
            )
            .group(),
            Kind::LetOperator {
                name,
                parameters,
                body,
                value,
            } => {
                let prefix = if self.module.recursive.contains(name) {
                    text("LET RECURSIVE ")
                        .append(self.symbol(*name))
                        .append("(")
                        .append(text(
                            std::iter::repeat_n("_", parameters.len())
                                .collect::<Vec<_>>()
                                .join(", "),
                        ))
                        .append(")")
                        .append(RcDoc::hardline())
                } else if let Some(annotation) = self.type_annotation(*name) {
                    text("LET")
                        .append(RcDoc::hardline())
                        .append(text(annotation))
                        .append(RcDoc::hardline())
                } else {
                    text("LET ")
                };
                let signature = if parameters.is_empty() {
                    self.symbol(*name)
                } else {
                    self.symbol(*name)
                        .append("(")
                        .append(intersperse_balanced(
                            parameters.iter().map(|parameter| self.symbol(*parameter)),
                            text(", "),
                        ))
                        .append(")")
                };
                parens(
                    prefix
                        .append(signature)
                        .append(" == ")
                        .append(self.expr(*body))
                        .append(RcDoc::line())
                        .append("IN ")
                        .append(self.expr(*value)),
                )
                .group()
            }
            Kind::LetFunction {
                name,
                binder,
                domain,
                body,
                value,
            } => parens(
                text("LET ")
                    .append(self.symbol(*name))
                    .append("[")
                    .append(self.symbol(*binder))
                    .append(" \\in ")
                    .append(self.expr(*domain))
                    .append("] == ")
                    .append(self.expr(*body))
                    .append(RcDoc::line())
                    .append("IN ")
                    .append(self.expr(*value)),
            )
            .group(),
            Kind::Stutter { action, frame } => text("[")
                .append(self.expr(*action))
                .append("]_")
                .append(self.expr(*frame)),
            Kind::TemporalStep {
                persistent: false,
                action,
                frame,
            } => parens(
                text("[]<><<")
                    .append(self.expr(*action))
                    .append(">>_")
                    .append(self.expr(*frame)),
            ),
            Kind::TemporalStep {
                persistent: true,
                action,
                frame,
            } => parens(
                text("<>[][")
                    .append(self.expr(*action))
                    .append("]_")
                    .append(self.expr(*frame)),
            ),
            Kind::Fairness {
                strong,
                frame,
                action,
            } => text(if *strong { "SF_" } else { "WF_" })
                .append(self.expr(*frame))
                .append("(")
                .append(self.expr(*action))
                .append(")"),
        }
    }

    pub(super) fn render(&self, doc: Doc) -> String {
        let mut output = vec![];
        doc.render(100, &mut output).expect("render into memory");
        String::from_utf8(output).expect("UTF-8 printer")
    }
}
