mod classes;
mod reach;
#[cfg(test)]
mod replay_tests;
mod trigger;

use crate::ast::{Binder, DeclKind, ExprKind, Pattern, Span};
use crate::backend::core;
use crate::check::Checked;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(crate) use classes::{Class, classify};
pub(crate) use trigger::{check, check_module_name, observable};

#[derive(Clone, Debug)]
pub(crate) struct Entry {
    pub text: String,
    pub class: Class,
    pub first: Option<Span>,
    pub string: bool,
    pub records: BTreeSet<String>,
    pub constructors: BTreeSet<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Field(String),
    Numeral(String),
    Literal(String),
    Late(String),
}

impl Item {
    pub fn text(&self) -> &str {
        match self {
            Item::Field(text) | Item::Numeral(text) | Item::Literal(text) | Item::Late(text) => {
                text
            }
        }
    }
}

pub(crate) struct NameOrder {
    pub entries: Vec<Entry>,
}

impl NameOrder {
    pub(crate) fn items(&self) -> Vec<Item> {
        let mut names = vec![];
        let mut literals = vec![];
        for entry in &self.entries {
            match entry.class {
                Class::Field => names.push(Item::Field(entry.text.clone())),
                Class::Numeral => names.push(Item::Numeral(entry.text.clone())),
                Class::Literal => literals.push(Item::Literal(entry.text.clone())),
                Class::Fixed(_) => {}
            }
        }
        names.extend(literals);
        names
    }

    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub(crate) fn ranks(&self) -> HashMap<String, usize> {
        self.items()
            .into_iter()
            .enumerate()
            .map(|(rank, item)| (item.text().to_owned(), rank))
            .collect()
    }
}

pub(crate) fn name_order(checked: &Checked, model: &core::Model) -> NameOrder {
    let enum_values = checked
        .enums
        .iter()
        .flat_map(|(owner, values)| {
            values.iter().map(move |value| {
                (
                    super::symmetry_model_value(checked, owner, value),
                    (owner.clone(), value.clone()),
                )
            })
        })
        .collect::<BTreeMap<_, _>>();
    let mut order = Builder {
        enum_values,
        entries: vec![],
        index: HashMap::new(),
    };
    order.add("tag", None);
    let messages = checked
        .records
        .iter()
        .filter(|(_, record)| record.is_message())
        .map(|(name, _)| name.as_str())
        .collect::<BTreeSet<_>>();
    let field_names = checked
        .records
        .values()
        .flat_map(|record| record.constructors.values().flatten())
        .map(|(field, _)| field.as_str())
        .collect::<BTreeSet<_>>();
    let message_constructor = |name: &str| {
        checked
            .constructors
            .get(name)
            .is_some_and(|owner| messages.contains(owner.as_str()))
    };
    for declaration in &checked.declarations {
        match &declaration.kind {
            DeclKind::Record { fields, .. } => {
                for field in fields {
                    order.add(&field.name, Some(&field.span));
                }
            }
            DeclKind::Message(constructors) => {
                for constructor in constructors {
                    if message_constructor(&constructor.name) {
                        order.add(&constructor.name, Some(&constructor.span));
                    }
                    for field in &constructor.fields {
                        order.add(&field.name, Some(&field.span));
                    }
                }
            }
            _ => crate::check::visit_syntax_declaration(declaration, &mut |expression| {
                let span = Some(&expression.span);
                match &expression.kind {
                    ExprKind::String(text) => order.add_string(text, span),
                    ExprKind::Name(name) if message_constructor(name) => {
                        order.add(name, span);
                    }
                    ExprKind::Record {
                        constructor,
                        fields,
                        ..
                    } => {
                        if message_constructor(constructor) {
                            order.add(constructor, span);
                        }
                        for (field, _, field_span) in fields {
                            order.add(field, Some(field_span));
                        }
                    }
                    ExprKind::Member(_, field) if field_names.contains(field.as_str()) => {
                        order.add(field, span);
                    }
                    ExprKind::Case(_, arms) => {
                        for (pattern, _) in arms {
                            order.add_pattern(pattern, &expression.span, &message_constructor);
                        }
                    }
                    ExprKind::Map { binders, .. }
                    | ExprKind::SetFilter { binders, .. }
                    | ExprKind::SetMap { binders, .. }
                    | ExprKind::ListFilter { binders, .. }
                    | ExprKind::ListMap { binders, .. } => {
                        for Binder { pattern, span, .. } in binders {
                            if let Some(pattern) = pattern {
                                order.add_pattern(pattern, span, &message_constructor);
                            }
                        }
                    }
                    ExprKind::Quant {
                        pattern: Some(pattern),
                        binder_span,
                        ..
                    } => order.add_pattern(pattern, binder_span, &message_constructor),
                    _ => {}
                }
            }),
        }
    }
    for (name, record) in &checked.records {
        for (constructor, fields) in &record.constructors {
            if messages.contains(name.as_str()) {
                order.add(constructor, None);
            }
            for (field, _) in fields {
                order.add(field, None);
            }
        }
    }
    for record in model.records.values() {
        for (constructor, fields) in &record.constructors {
            if record.is_message() {
                order.add(constructor, None);
            }
            for (field, _) in fields {
                order.add(field, None);
            }
        }
    }
    for expression in &model.expressions {
        if let core::ExprKind::Literal(core::Literal::String(text)) = &expression.kind {
            order.add_string(text, Some(&expression.origin));
        }
    }
    for (name, record) in &checked.records {
        for (constructor, fields) in &record.constructors {
            if messages.contains(name.as_str())
                && let Some(&at) = order.index.get(constructor)
            {
                order.entries[at].records.insert(name.clone());
                order.entries[at].constructors.insert(name.clone());
            }
            for (field, _) in fields {
                if let Some(&at) = order.index.get(field) {
                    order.entries[at].records.insert(name.clone());
                }
            }
        }
    }
    for (owner, record) in &model.records {
        let name = &model.symbol(*owner).source_name;
        for (constructor, fields) in &record.constructors {
            if record.is_message()
                && let Some(&at) = order.index.get(constructor)
            {
                order.entries[at].records.insert(name.clone());
                order.entries[at].constructors.insert(name.clone());
            }
            for (field, _) in fields {
                if let Some(&at) = order.index.get(field) {
                    order.entries[at].records.insert(name.clone());
                }
            }
        }
    }
    NameOrder {
        entries: order.entries,
    }
}

struct Builder {
    enum_values: BTreeMap<String, (String, String)>,
    entries: Vec<Entry>,
    index: HashMap<String, usize>,
}

impl Builder {
    fn add(&mut self, text: &str, span: Option<&Span>) -> usize {
        if let Some(&at) = self.index.get(text) {
            if self.entries[at].first.is_none() {
                self.entries[at].first = span.cloned();
            }
            return at;
        }
        let at = self.entries.len();
        self.entries.push(Entry {
            text: text.to_owned(),
            class: classify(text, &self.enum_values),
            first: span.cloned(),
            string: false,
            records: BTreeSet::new(),
            constructors: BTreeSet::new(),
        });
        self.index.insert(text.to_owned(), at);
        at
    }

    fn add_string(&mut self, text: &str, span: Option<&Span>) {
        let at = self.add(text, span);
        let entry = &mut self.entries[at];
        if !entry.string {
            entry.string = true;
            if span.is_some() {
                entry.first = span.cloned();
            }
        }
    }

    fn add_pattern(&mut self, pattern: &Pattern, span: &Span, message: &impl Fn(&str) -> bool) {
        match pattern {
            Pattern::Name(name) if message(name) => {
                self.add(name, Some(span));
            }
            Pattern::Name(_) => {}
            Pattern::Tuple(values) => {
                for value in values {
                    self.add_pattern(value, span, message);
                }
            }
            Pattern::Constructor { name, fields, .. } => {
                if message(name) {
                    self.add(name, Some(span));
                }
                for field in fields {
                    self.add(&field.name, Some(&field.span));
                }
            }
        }
    }
}
