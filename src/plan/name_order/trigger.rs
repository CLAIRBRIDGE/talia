use super::classes::Fixed;
use super::*;
use crate::ast;
use crate::backend::core::{Builtin, ValueType};

pub(crate) struct OrderRead {
    pub origin: Span,
    pub operation: &'static str,
    pub strings: bool,
    pub records: BTreeSet<String>,
    pub generic: bool,
}

fn operation(builtin: Builtin) -> Option<&'static str> {
    Some(match builtin {
        Builtin::SetPick => "pick",
        Builtin::FoldSet => "fold_set",
        Builtin::FoldFunction => "fold_function",
        Builtin::FoldFunctionOn => "fold_function_on",
        Builtin::MapInverse => "functions.inverse",
        _ => return None,
    })
}

pub(crate) fn order_reads(model: &core::Model) -> Vec<OrderRead> {
    let reachable = super::reach::reachable(model);
    let instances = super::reach::instances(model, &reachable);
    let mut reads = vec![];
    for id in &reachable {
        let expression = model.expression(*id);
        let core::ExprKind::Builtin(builtin, arguments) = &expression.kind else {
            continue;
        };
        let Some(operation) = operation(*builtin) else {
            continue;
        };
        let mut read = OrderRead {
            origin: expression.origin.clone(),
            operation,
            strings: false,
            records: BTreeSet::new(),
            generic: false,
        };
        let mut walk = Walk {
            model,
            instances: &instances,
            read: &mut read,
            records: BTreeSet::new(),
            variables: BTreeSet::new(),
        };
        for argument in arguments {
            let ty = &model.expression(*argument).ty;
            if !matches!(ty, ValueType::Function(..)) {
                walk.holds(ty, false);
            }
        }
        if read.strings || !read.records.is_empty() {
            reads.push(read);
        }
    }
    reads
}

struct Walk<'a> {
    model: &'a core::Model,
    instances: &'a super::reach::Instances,
    read: &'a mut OrderRead,
    records: BTreeSet<core::SymbolId>,
    variables: BTreeSet<usize>,
}

impl Walk<'_> {
    fn holds(&mut self, ty: &ValueType, in_record: bool) {
        let (model, instances) = (self.model, self.instances);
        ty.any(|ty| {
            match ty {
                ValueType::String => self.read.strings = true,
                ValueType::Variable(variable) => match (in_record, instances.types(*variable)) {
                    (false, Some(types)) => {
                        if self.variables.insert(*variable) {
                            for ty in types {
                                self.holds(ty, false);
                            }
                        }
                    }
                    _ => {
                        self.read.generic = true;
                        self.read.strings = true;
                        for owner in model.records.keys() {
                            self.holds(&ValueType::Record(*owner), true);
                        }
                    }
                },
                ValueType::Record(owner) if self.records.insert(*owner) => {
                    (self.read.records).insert(model.symbol(*owner).source_name.clone());
                    if let Some(record) = model.records.get(owner) {
                        for (_, field) in record.constructors.values().flatten() {
                            self.holds(field, true);
                        }
                    }
                }
                _ => {}
            }
            false
        });
    }
}

pub(crate) const ORDER_FREE_LIBRARY: [(&str, &str); 3] = [
    (
        "talia__functions__sum",
        "a sum of integers is the same in any order; TLC's 32-bit overflow of an \
         intermediate result can depend on the order of the fold: that is an open backlog \
         row, and a name list does not repair it",
    ),
    (
        "talia__functions__sum_on",
        "a sum of integers over some keys, the same in any order (overflow: as above)",
    ),
    (
        "talia__dyadic__sum",
        "exact addition of dyadic rationals; `dyadic.add` reduces each partial sum by the \
         common power of two to one record per value, so every order gives the same record \
         (overflow: as above)",
    ),
];

pub(crate) fn observable(model: &core::Model) -> bool {
    !order_reads(model).is_empty()
}

pub(crate) fn check(checked: &Checked, model: &core::Model) -> ast::Result<()> {
    check_with_module(checked, model, None)
}

pub(crate) fn check_module_name(
    checked: &Checked,
    model: &core::Model,
    module: &str,
) -> ast::Result<()> {
    check_with_module(checked, model, Some(module))
}

fn check_with_module(
    checked: &Checked,
    model: &core::Model,
    module: Option<&str>,
) -> ast::Result<()> {
    let mut reads = order_reads(model);
    if reads.is_empty() {
        return Ok(());
    }
    reads.sort_by_key(|read| read.generic);
    let order = name_order(checked, model);
    for entry in &order.entries {
        let fixed = match &entry.class {
            Class::Fixed(fixed) => fixed.clone(),
            _ if module == Some(entry.text.as_str()) => Fixed::Module,
            _ => continue,
        };
        let string = entry
            .string
            .then(|| reads.iter().find(|read| read.strings))
            .flatten();
        let record = entry.records.iter().find_map(|name| {
            let read = reads.iter().find(|read| read.records.contains(name))?;
            Some((name, read))
        });
        let (subject, help, read) = match (string, record) {
            (Some(read), _) => (
                format!("the string \"{}\"", entry.text),
                "use another string",
                read,
            ),
            (None, Some((owner, read))) if entry.constructors.contains(owner) => (
                format!("the constructor {} of type {owner}", entry.text),
                "rename the constructor",
                read,
            ),
            (None, Some((owner, read))) => (
                format!("the field name {} of type {owner}", entry.text),
                "rename the field",
                read,
            ),
            (None, None) => continue,
        };
        let span = entry.first.clone().unwrap_or_else(|| read.origin.clone());
        let place = std::path::Path::new(&read.origin.file)
            .file_name()
            .map_or(read.origin.file.clone(), |name| {
                name.to_string_lossy().into_owned()
            });
        let operands = if read.generic {
            "has an operand of a generic type, which a call can give such a value"
        } else {
            "compares values that can hold it"
        };
        return Err(span.error(format!(
            "{subject} cannot take part in Talia's order of names: {}. The {} at {place}:{} \
             {operands}.\n  help: {help}",
            fixed.reason(),
            read.operation,
            read.origin.line,
        )));
    }
    Ok(())
}
