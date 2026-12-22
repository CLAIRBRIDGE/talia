use super::*;
use std::sync::Arc;

pub(super) fn symbolic_update_map(mut map: Term, keys: &[Term], value: Term, fixed: bool) -> Term {
    let ValueType::Map(key_type, value_type) = &map.ty else {
        unreachable!("checked nested map update")
    };
    let mut operands = keys.iter().map(|key| key.text.as_str()).collect::<Vec<_>>();
    operands.extend([map.text.as_str(), value.text.as_str()]);
    let previous = collection_name(&operands);
    let original = std::mem::replace(&mut map.text, previous.clone());
    let mut values = format!(
        "({} {})",
        map_values_selector(key_type, value_type),
        map.text
    );
    let mut domain = format!(
        "({} {})",
        map_domain_selector(key_type, value_type),
        map.text
    );
    let mut size = format!("({} {})", map_size_selector(key_type, value_type), map.text);
    let written = if keys.len() == 1 {
        value
    } else {
        let inner = Term {
            text: format!("(select {values} {})", keys[0].text),
            ty: value_type.as_ref().clone(),
        };
        symbolic_update_map(inner, &keys[1..], value, false)
    };
    values = format!("(store {values} {} {})", keys[0].text, written.text);
    if !fixed {
        size = format!("(+ {size} (ite (select {domain} {}) 0 1))", keys[0].text);
        domain = format!("(store {domain} {} true)", keys[0].text);
    }
    map.text = format!(
        "({} {values} {domain} {size})",
        map_constructor(key_type, value_type)
    );
    map.text = format!("(let (({previous} {original})) {})", map.text);
    map
}

pub(super) fn set_term(ty: &ValueType, items: &[DomainItem]) -> Result<String, String> {
    let ValueType::Set(element) = ty else {
        return Err(format!("expected set type, found {ty:?}"));
    };
    let mut set = CollectionChain::new(format!(
        "((as const (Array {} Bool)) false)",
        sort(element)?
    ));
    for item in items {
        set.store(&item.value.text, "true", &item.condition);
    }
    Ok(set.finish())
}

pub(super) fn list_term_from_text(
    element: &ValueType,
    values: &[String],
    fallback: &str,
) -> String {
    let base = format!(
        "((as const (Array Int {})) {fallback})",
        sort(element).expect("validated list element type")
    );
    let array = store_array(&base, values.len(), |index| values[index].clone());
    format!("({} {array} {})", list_constructor(element), values.len())
}

pub(super) fn bounded_sequence_items(
    element: &ValueType,
    candidates: &[Term],
    set: &str,
    bound: &str,
    model: &core::Model,
    list_bound: usize,
) -> Result<Vec<DomainItem>, String> {
    fn sequences(
        candidates: &[Term],
        element: &ValueType,
        set: &str,
        bound: &str,
        capacity: usize,
        fallback: &str,
        prefix: &mut Vec<String>,
        output: &mut Vec<DomainItem>,
    ) {
        let mut conditions = vec![
            format!("(<= 0 {bound})"),
            format!("(<= {} {bound})", prefix.len()),
        ];
        conditions.extend(prefix.iter().map(|value| format!("(select {set} {value})")));
        output.push(DomainItem {
            value: Term {
                text: list_term_from_text(element, prefix, fallback),
                ty: ValueType::List(Arc::new(element.clone())),
            },
            condition: and(&conditions),
        });
        if prefix.len() < capacity {
            for candidate in candidates {
                prefix.push(candidate.text.clone());
                sequences(
                    candidates, element, set, bound, capacity, fallback, prefix, output,
                );
                prefix.pop();
            }
        }
    }
    let mut count = 1usize;
    let mut level = 1usize;
    for _ in 0..list_bound {
        level = level.saturating_mul(candidates.len());
        count = count.saturating_add(level);
        if count > MAX_FOLD_DOMAIN || level == 0 {
            break;
        }
    }
    if count > MAX_FOLD_DOMAIN {
        return Err(format!(
            "not supported on --engine symbolic yet: list.bounded with {} values and length up to {list_bound} has more than {MAX_FOLD_DOMAIN} lists",
            candidates.len()
        ));
    }
    let fallback = default_value(element, model)?;
    let mut output = Vec::with_capacity(count);
    sequences(
        candidates,
        element,
        set,
        bound,
        list_bound,
        &fallback,
        &mut Vec::new(),
        &mut output,
    );
    Ok(output)
}

pub(super) fn bounded_array(
    element: &ValueType,
    fallback: &str,
    list_bound: usize,
    value: impl Fn(usize) -> String,
) -> Result<String, String> {
    let base = format!("((as const (Array Int {})) {fallback})", sort(element)?);
    Ok(store_array(&base, list_bound, value))
}

pub(super) fn product(choices: &[Vec<Term>], limit: usize) -> Option<Vec<Vec<Term>>> {
    let mut output = vec![Vec::new()];
    for choices in choices {
        if choices.is_empty() {
            return Some(Vec::new());
        }
        if output.len().checked_mul(choices.len())? > limit {
            return None;
        }
        let mut next = Vec::with_capacity(output.len() * choices.len());
        for prefix in output {
            for value in choices {
                let mut row = prefix.clone();
                row.push(value.clone());
                next.push(row);
            }
        }
        output = next;
    }
    Some(output)
}

#[derive(Default)]
struct CollectionNames {
    used: BTreeSet<usize>,
    next: usize,
    #[cfg(test)]
    scanned: usize,
}
impl CollectionNames {
    fn include(&mut self, text: &str) {
        #[cfg(test)]
        {
            self.scanned += text.len();
        }
        for (offset, prefix) in text.match_indices("collection_previous_") {
            let mut index = 0usize;
            for (position, digit) in text[offset + prefix.len()..].bytes().enumerate() {
                if !digit.is_ascii_digit() {
                    break;
                }
                let Some(value) = index
                    .checked_mul(10)
                    .and_then(|n| n.checked_add((digit - b'0') as usize))
                else {
                    break;
                };
                index = value;
                self.used.insert(index);
                if position == 0 && digit == b'0' {
                    break;
                }
            }
        }
    }
    fn fresh(&mut self) -> String {
        while self.used.contains(&self.next) {
            self.next += 1;
        }
        let name = format!("collection_previous_{}", self.next);
        self.include(&name);
        name
    }
}

pub(super) struct CollectionChain {
    base: String,
    suffixes: Vec<String>,
    names: CollectionNames,
    prefixes: Vec<String>,
}
impl CollectionChain {
    pub(super) fn new(base: String) -> Self {
        let mut names = CollectionNames::default();
        names.include(&base);
        Self {
            base,
            suffixes: Vec::new(),
            prefixes: Vec::new(),
            names,
        }
    }
    pub(super) fn wrap(&mut self, operands: &[&str], suffix: impl FnOnce(&str) -> String) {
        for operand in operands {
            self.names.include(operand);
        }
        let previous = self.names.fresh();
        let suffix = suffix(&previous);
        self.names.include(&suffix);
        self.prefixes.push(format!("(let (({previous} "));
        self.suffixes.push(suffix);
    }
    pub(super) fn store(&mut self, key: &str, value: &str, guard: &str) {
        self.wrap(&[key, value, guard], |previous| {
            format!(")) (ite {guard} (store {previous} {key} {value}) {previous}))")
        });
    }
    pub(super) fn finish(self) -> String {
        let capacity = self.base.len()
            + self.prefixes.iter().map(String::len).sum::<usize>()
            + self.suffixes.iter().map(String::len).sum::<usize>();
        let mut output = String::with_capacity(capacity);
        for prefix in self.prefixes.iter().rev() {
            output.push_str(prefix);
        }
        output.push_str(&self.base);
        for suffix in self.suffixes {
            output.push_str(&suffix);
        }
        output
    }
}

fn store_array(base: &str, length: usize, value: impl Fn(usize) -> String) -> String {
    use std::fmt::Write;
    let mut array = "(store ".repeat(length);
    array.push_str(base);
    for index in 0..length {
        write!(array, " {index} {})", value(index)).unwrap();
    }
    array
}

pub(super) fn collection_name(operands: &[&str]) -> String {
    let mut names = CollectionNames::default();
    for operand in operands {
        names.include(operand);
    }
    names.fresh()
}

pub(super) fn conditional_store(array: &str, key: &str, value: &str, guard: &str) -> String {
    let mut chain = CollectionChain::new(array.into());
    chain.store(key, value, guard);
    chain.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn audit32_collection_chain_scans_each_layer_once() {
        fn legacy(array: &str, key: &str, guard: &str) -> String {
            let previous = (0..)
                .map(|n| format!("collection_previous_{n}"))
                .find(|name| [array, key, guard].iter().all(|s| !s.contains(name)))
                .unwrap();
            format!(
                "(let (({previous} {array})) (ite {guard} (store {previous} {key} true) {previous}))"
            )
        }
        let base = "collection_previous_10";
        for length in [24, 48] {
            let mut chain = CollectionChain::new(base.into());
            let mut expected = base.to_owned();
            for index in 0..length {
                let key = index.to_string();
                let guard = format!("guard_{index}");
                chain.store(&key, "true", &guard);
                expected = legacy(&expected, &key, &guard);
            }
            let scanned = chain.names.scanned;
            let actual = chain.finish();
            assert_eq!(actual, expected);
            assert!(
                scanned < actual.len() * 2,
                "scanned {scanned} bytes for {} output bytes",
                actual.len()
            );
            let values = (0..length).map(|n| n.to_string()).collect::<Vec<_>>();
            let mut expected = "((as const (Array Int Int)) 0)".to_owned();
            for (index, value) in values.iter().enumerate() {
                expected = format!("(store {expected} {index} {value})");
            }
            assert_eq!(
                bounded_array(&ValueType::Int, "0", length, |n| values[n].clone()).unwrap(),
                expected
            );
            assert_eq!(
                list_term_from_text(&ValueType::Int, &values, "0"),
                format!(
                    "({} {expected} {length})",
                    list_constructor(&ValueType::Int)
                )
            );
        }
        assert_eq!(
            collection_name(&["collection_previous_10", "collection_previous_0"]),
            "collection_previous_2"
        );
    }
}
