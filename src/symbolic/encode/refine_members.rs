use super::*;

#[cfg(test)]
#[path = "tests/refine_members.rs"]
mod tests;
pub(super) const MAX_WRITTEN_BYTES: usize = 1 << 20;
pub(super) const MAX_JOB_WRITTEN_BYTES: usize = 64 << 20;
const PARAMETER: &str = "rp_m";

#[derive(Clone, Default)]
pub(super) struct Written {
    bytes: usize,
    names: BTreeMap<String, String>,
    expanded: BTreeMap<String, usize>,
    next: usize,
}

impl Written {
    pub(super) fn flushed(&mut self) {
        self.names.clear();
    }

    fn expanded_len(&self, text: &str) -> usize {
        let mut total = text.len();
        for atom in text.split(|c: char| c == '(' || c == ')' || c.is_whitespace()) {
            if let Some(size) = self.expanded.get(atom) {
                total += size;
            }
        }
        total
    }
}

impl Encoder<'_> {
    pub(super) fn written_refinement(
        &mut self,
        map_sort: &ValueType,
        map: &str,
        domain: &str,
        binder: &str,
        (valid, value_valid): (&str, &str),
        key_refinement: &core::Refinement,
    ) -> Result<Option<String>, String> {
        let ValueType::Map(key, _) = map_sort else {
            return Ok(None);
        };
        let range = if key_slots::listed_by_terms(key) {
            self.finite_terms(key, key_refinement)?
                .map(|keys| keys.into_iter().map(|key| key.text).collect::<Vec<_>>())
        } else {
            None
        };
        let range = range.as_deref();
        let valid = if range.is_some() { value_valid } else { valid };
        if valid.contains("(forall ") || valid.contains("(exists ") {
            return Ok(None);
        }
        if range.is_none() && valid == "true" {
            return Ok(None);
        }
        let mut body = self.written.expanded_len(valid).max(1);
        if range.is_some() {
            body += domain.len() + 32;
        }
        let members = match range {
            Some(range) if range.len() <= MAX_WRITTEN_BYTES / body => range.to_vec(),
            Some(_) => return Ok(None),
            None => match self.sort_members(key, MAX_WRITTEN_BYTES / body) {
                Some(members) => members,
                None => return Ok(None),
            },
        };
        let key_sort = self.cached_sort(key)?;
        let written = |domain: &str, valid: &str| {
            let copies = if valid == "true" {
                "true".to_owned()
            } else {
                written_out(domain, binder, valid, &members)
            };
            match (range.is_some(), copies.as_str()) {
                (true, "true") => only_members(domain, &key_sort, &members),
                (true, _) => format!(
                    "(and {} {copies})",
                    only_members(domain, &key_sort, &members)
                ),
                (false, _) => copies,
            }
        };
        let cost = members.len() * body;
        if self.written.bytes + cost > MAX_JOB_WRITTEN_BYTES {
            return Ok(None);
        }
        self.written.bytes += cost;
        let replace = |text: &str| {
            if is_atom(map) {
                replace_symbol(text, map, PARAMETER)
            } else {
                text.replace(map, PARAMETER)
            }
        };
        let template = written(&replace(domain), &replace(valid));
        if !closed(&template) {
            return Ok(Some(written(domain, valid)));
        }
        let sort = self.cached_sort(map_sort)?;
        let name = if let Some(name) = self.written.names.get(&template) {
            name.clone()
        } else {
            let name = format!("rp_{}", self.written.next);
            self.written.next += 1;
            self.pending_definitions.push(format!(
                "(define-fun {name} (({PARAMETER} {sort})) Bool {template})"
            ));
            self.written.expanded.insert(name.clone(), cost);
            self.written.names.insert(template, name.clone());
            name
        };
        Ok(Some(format!("({name} {map})")))
    }
    pub(super) fn sort_members(&self, ty: &ValueType, limit: usize) -> Option<Vec<String>> {
        self.members_on_path(ty, limit, &mut Vec::new())
    }

    fn members_on_path(
        &self,
        ty: &ValueType,
        limit: usize,
        path: &mut Vec<SymbolId>,
    ) -> Option<Vec<String>> {
        let members = match ty {
            ValueType::Bool => vec!["false".into(), "true".into()],
            ValueType::Enum(owner) => {
                let Some(DefinitionKind::Enum(variants)) = self
                    .model
                    .definitions
                    .iter()
                    .find(|definition| definition.symbol == *owner)
                    .map(|definition| &definition.kind)
                else {
                    return None;
                };
                variants
                    .iter()
                    .map(|variant| enum_value(*owner, variant))
                    .collect()
            }
            ValueType::Tuple(elements) => {
                let fields = elements
                    .iter()
                    .map(|element| self.members_on_path(element, limit, path))
                    .collect::<Option<Vec<_>>>()?;
                combine(&tuple_constructor(ty), &fields, limit)?
            }
            ValueType::Record(owner) => {
                if path.contains(owner) {
                    return None;
                }
                path.push(*owner);
                let mut members = Vec::new();
                for (constructor, fields) in &self.model.records[owner].constructors {
                    let fields = fields
                        .iter()
                        .map(|(_, field)| self.members_on_path(field, limit, path))
                        .collect::<Option<Vec<_>>>()?;
                    let name = record_constructor(*owner, constructor);
                    members.extend(combine(&name, &fields, limit - members.len())?);
                    if members.len() > limit {
                        return None;
                    }
                }
                path.pop();
                members
            }
            _ => return None,
        };
        (members.len() <= limit).then_some(members)
    }
}

fn combine(constructor: &str, fields: &[Vec<String>], limit: usize) -> Option<Vec<String>> {
    if fields.is_empty() {
        return Some(vec![constructor.into()]);
    }
    let mut rows = vec![Vec::<&str>::new()];
    for values in fields {
        if rows.len().checked_mul(values.len())? > limit {
            return None;
        }
        rows = rows
            .iter()
            .flat_map(|row| {
                values.iter().map(move |value| {
                    let mut next = row.clone();
                    next.push(value.as_str());
                    next
                })
            })
            .collect();
    }
    Some(
        rows.into_iter()
            .map(|row| format!("({constructor} {})", row.join(" ")))
            .collect(),
    )
}
fn only_members(domain: &str, key_sort: &str, members: &[String]) -> String {
    let kept = members.iter().fold(
        format!("((as const (Array {key_sort} Bool)) false)"),
        |array, member| format!("(store {array} {member} (select {domain} {member}))"),
    );
    format!("(= {domain} {kept})")
}

pub(super) fn written_out(domain: &str, binder: &str, valid: &str, members: &[String]) -> String {
    let copies = members
        .iter()
        .map(|member| {
            format!(
                "(=> (select {domain} {member}) {})",
                replace_symbol(valid, binder, member)
            )
        })
        .collect::<Vec<_>>();
    match copies.len() {
        0 => "true".into(),
        1 => copies.into_iter().next().unwrap(),
        _ => format!("(and {})", copies.join(" ")),
    }
}

fn closed(text: &str) -> bool {
    text.split(|c: char| c == '(' || c == ')' || c.is_whitespace())
        .all(|atom| {
            atom.is_empty()
                || atom == PARAMETER
                || matches!(
                    atom,
                    "true"
                        | "false"
                        | "and"
                        | "or"
                        | "not"
                        | "=>"
                        | "="
                        | "<="
                        | "<"
                        | ">="
                        | ">"
                        | "+"
                        | "-"
                        | "*"
                        | "div"
                        | "mod"
                        | "abs"
                        | "ite"
                        | "select"
                        | "store"
                        | "as"
                        | "const"
                        | "Array"
                        | "Int"
                        | "Bool"
                        | "_"
                        | "is"
                )
                || atom.chars().all(|c| c.is_ascii_digit() || c == '.')
                || ["rp_", "p_"].iter().any(|prefix| {
                    atom.strip_prefix(prefix).is_some_and(|rest| {
                        !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit())
                    })
                })
                || ["E_", "L_", "M_", "R_", "T_"].iter().any(|prefix| {
                    atom.strip_prefix(prefix).is_some_and(|rest| {
                        !rest.is_empty()
                            && rest.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                    })
                })
        })
}

fn symbol_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || "~!@$%^&*_-+=<>.?/".contains(c)
}
pub(super) fn replace_symbol(text: &str, name: &str, with: &str) -> String {
    let mut output = String::with_capacity(text.len());
    let mut rest = text;
    let mut previous: Option<char> = None;
    while let Some(at) = rest.find(name) {
        let before = rest[..at].chars().next_back().or(previous);
        let after = rest[at + name.len()..].chars().next();
        output.push_str(&rest[..at]);
        if before.is_some_and(symbol_char) || after.is_some_and(symbol_char) {
            output.push_str(name);
        } else {
            output.push_str(with);
        }
        previous = name.chars().next_back();
        rest = &rest[at + name.len()..];
    }
    output.push_str(rest);
    output
}
