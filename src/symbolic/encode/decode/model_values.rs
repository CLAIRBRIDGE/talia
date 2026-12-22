use super::*;
use std::rc::Rc;

fn substitute(
    value: &ModelValue,
    name: &str,
    replacement: &ModelValue,
    memo: &mut BTreeMap<usize, ModelValue>,
) -> ModelValue {
    let key = Rc::as_ptr(value) as usize;
    if let Some(result) = memo.get(&key) {
        return result.clone();
    }
    let result = match value.as_ref() {
        Node::Atom(value) if value == name => replacement.clone(),
        Node::Atom(_) => value.clone(),
        Node::List(values) => list(
            values
                .iter()
                .map(|value| substitute(value, name, replacement, memo))
                .collect(),
        ),
    };
    memo.insert(key, result.clone());
    result
}

fn same(
    left: &ModelValue,
    right: &ModelValue,
    seen: &mut std::collections::BTreeSet<(usize, usize)>,
) -> bool {
    if Rc::ptr_eq(left, right) {
        return true;
    }
    let key = (Rc::as_ptr(left) as usize, Rc::as_ptr(right) as usize);
    if !seen.insert(key) {
        return true;
    }
    match (left.as_ref(), right.as_ref()) {
        (Node::Atom(a), Node::Atom(b)) => a == b,
        (Node::List(a), Node::List(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b, seen))
        }
        _ => false,
    }
}

fn simplify(value: &ModelValue, memo: &mut BTreeMap<usize, ModelValue>) -> ModelValue {
    let key = Rc::as_ptr(value) as usize;
    if let Some(result) = memo.get(&key) {
        return result.clone();
    }
    let Node::List(children) = value.as_ref() else {
        return value.clone();
    };
    let values = children
        .iter()
        .map(|value| simplify(value, memo))
        .collect::<Vec<_>>();
    let result = if let Some(operator) = values.first() {
        match (operator.as_ref(), values.as_slice()) {
            (Node::Atom(op), [_, value]) if op == "not" && model_atom_is(value, "true") => {
                atom("false")
            }
            (Node::Atom(op), [_, value]) if op == "not" && model_atom_is(value, "false") => {
                atom("true")
            }
            (Node::Atom(op), [_, left, right]) if op == "=" => atom(
                (same(left, right, &mut std::collections::BTreeSet::new())
                    || canonical(left) == canonical(right))
                .to_string(),
            ),
            (Node::Atom(op), [_, condition, yes, _])
                if op == "ite" && model_atom_is(condition, "true") =>
            {
                yes.clone()
            }
            (Node::Atom(op), [_, condition, _, no])
                if op == "ite" && model_atom_is(condition, "false") =>
            {
                no.clone()
            }
            (Node::Atom(op), [_, rest @ ..])
                if (op == "and" || op == "or")
                    && rest.iter().all(|value| {
                        model_atom_is(value, "true") || model_atom_is(value, "false")
                    }) =>
            {
                atom(
                    if op == "and" {
                        rest.iter().all(|value| model_atom_is(value, "true"))
                    } else {
                        rest.iter().any(|value| model_atom_is(value, "true"))
                    }
                    .to_string(),
                )
            }
            _ => list(values),
        }
    } else {
        list(values)
    };
    memo.insert(key, result.clone());
    result
}

fn constant_array(values: &[ModelValue]) -> bool {
    values.len() == 2
        && matches!(values[0].as_ref(), Node::List(head)
        if head.len() == 3 && model_atom_is(&head[0], "as") && model_atom_is(&head[1], "const"))
}

pub(super) fn canonical(value: &ModelValue) -> String {
    render(&canonical_tree(value))
}

pub(super) fn canonical_text(key: &str) -> Result<String, String> {
    if !key.contains("store") {
        return Ok(key.to_owned());
    }
    Ok(canonical(&Input::Text(key).expanded()?))
}

fn canonical_tree(value: &ModelValue) -> ModelValue {
    let Node::List(values) = value.as_ref() else {
        return value.clone();
    };
    let mut base = value;
    let mut stores = Vec::new();
    while let Node::List(values) = base.as_ref() {
        if values.len() != 4 || !model_atom_is(&values[0], "store") {
            break;
        }
        stores.push((&values[2], &values[3]));
        base = &values[1];
    }
    let constant = match base.as_ref() {
        Node::List(base_values) if constant_array(base_values) => base_values,
        _ if !stores.is_empty() => return value.clone(),
        _ => return list(values.iter().map(canonical_tree).collect()),
    };
    let default = canonical_tree(&constant[1]);
    let default_text = render(&default);
    let mut entries = BTreeMap::new();
    for (key, stored) in stores {
        let key = canonical_tree(key);
        entries
            .entry(render(&key))
            .or_insert_with(|| (key, canonical_tree(stored)));
    }
    let mut array = list(vec![constant[0].clone(), default]);
    for (key, stored) in entries.into_values() {
        if render(&stored) != default_text {
            array = list(vec![atom("store"), array, key, stored]);
        }
    }
    array
}

fn array_base(array: &ModelValue, key: &str) -> Result<ModelValue, String> {
    match array.as_ref() {
        Node::List(values) if constant_array(values) => Ok(values[1].clone()),
        Node::List(values) if values.len() == 3 && model_atom_is(&values[0], "lambda") => {
            let Node::List(bindings) = values[1].as_ref() else {
                return Err(format!("invalid array lambda from Z3: {}", render(array)));
            };
            let [binding] = bindings.as_slice() else {
                return Err(format!("invalid array lambda from Z3: {}", render(array)));
            };
            let Node::List(binding) = binding.as_ref() else {
                return Err(format!("invalid array lambda from Z3: {}", render(array)));
            };
            let Some(name) = binding.first() else {
                return Err(format!("invalid array lambda from Z3: {}", render(array)));
            };
            let Node::Atom(name) = name.as_ref() else {
                return Err(format!("invalid array lambda from Z3: {}", render(array)));
            };
            let key = Input::Text(key).expanded()?;
            Ok(simplify(
                &substitute(&values[2], name, &key, &mut BTreeMap::new()),
                &mut BTreeMap::new(),
            ))
        }
        _ => Err(format!(
            "unsupported array model from Z3: {}",
            render(array)
        )),
    }
}

pub(super) fn array_entries(
    value: &ModelValue,
) -> Result<(String, BTreeMap<String, String>), String> {
    let mut base = value;
    let mut entries = BTreeMap::new();
    while let Node::List(values) = base.as_ref() {
        if values.len() != 4 || !model_atom_is(&values[0], "store") {
            break;
        }
        let stored = render(&values[3]);
        let key = canonical(&values[2]);
        entries.entry(key).or_insert(stored);
        base = &values[1];
    }
    if let Node::List(values) = base.as_ref()
        && constant_array(values)
    {
        return Ok((render(&values[1]), entries));
    }
    Err(format!("unsupported array model from Z3: {}", render(base)))
}

pub(super) fn collect_array(
    value: &ModelValue,
    entries: &mut BTreeMap<String, bool>,
) -> Result<bool, String> {
    let mut base = value;
    while let Node::List(values) = base.as_ref() {
        if values.len() != 4 || !model_atom_is(&values[0], "store") {
            break;
        }
        let present = if model_atom_is(&values[3], "true") {
            true
        } else if model_atom_is(&values[3], "false") {
            false
        } else {
            return Err(format!(
                "non-Boolean set membership in Z3 model: {}",
                render(&values[3])
            ));
        };
        entries.entry(canonical(&values[2])).or_insert(present);
        base = &values[1];
    }
    if let Node::List(values) = base.as_ref()
        && constant_array(values)
    {
        if model_atom_is(&values[1], "true") {
            return Ok(true);
        }
        if model_atom_is(&values[1], "false") {
            return Ok(false);
        }
        return Err(format!(
            "invalid constant set model from Z3: {}",
            render(base)
        ));
    }
    Err(format!("unsupported set model from Z3: {}", render(base)))
}

pub(super) struct ArrayLookup<'a> {
    entries: BTreeMap<String, &'a ModelValue>,
    base: &'a ModelValue,
}
impl<'a> ArrayLookup<'a> {
    pub(super) fn new(mut base: &'a ModelValue) -> Self {
        let mut entries = BTreeMap::new();
        while let Node::List(values) = base.as_ref() {
            if values.len() != 4 || !model_atom_is(&values[0], "store") {
                break;
            }
            entries.entry(canonical(&values[2])).or_insert(&values[3]);
            base = &values[1];
        }
        Self { entries, base }
    }
    pub(super) fn value(&self, key: &str) -> Result<ModelValue, String> {
        match self.entries.get(&canonical_text(key)?) {
            Some(value) => Ok((*value).clone()),
            None => array_base(self.base, key),
        }
    }
}

#[cfg(test)]
mod cost_tests {
    use super::*;
    #[test]
    fn cost_array_lookup_preserves_shadowing_and_lazy_base_errors() {
        let mut array = atom("unsupported");
        for i in 0..20_000 {
            array = list(vec![
                atom("store"),
                array,
                atom((i % 10_000).to_string()),
                atom(i.to_string()),
            ]);
        }
        {
            let lookup = ArrayLookup::new(&array);
            for i in 0..10_000 {
                assert_eq!(
                    render(&lookup.value(&i.to_string()).unwrap()),
                    (i + 10_000).to_string()
                );
            }
            assert_eq!(
                lookup.value("absent").unwrap_err(),
                "unsupported array model from Z3: unsupported"
            );
        }
        while let Ok(Node::List(mut values)) = Rc::try_unwrap(array) {
            array = values.swap_remove(1);
        }
    }
}

#[cfg(test)]
mod canonical_tests {
    use super::*;

    const EMPTY: &str = "((as const (Array Int Bool)) false)";

    fn set(stores: &[(&str, &str)]) -> String {
        stores.iter().fold(EMPTY.to_owned(), |set, (key, value)| {
            format!("(store {set} {key} {value})")
        })
    }

    fn tree(text: &str) -> ModelValue {
        Input::Text(text).expanded().unwrap()
    }

    #[test]
    fn one_set_key_printed_two_ways_is_one_key() {
        let one_two = set(&[("1", "true"), ("2", "true")]);
        let two_one = set(&[("2", "true"), ("1", "true")]);
        let with_default = set(&[("2", "true"), ("3", "false"), ("1", "true")]);
        let values = tree(&format!(
            "(store ((as const (Array (Array Int Bool) Int)) 0) {two_one} 2)"
        ));
        let lookup = ArrayLookup::new(&values);
        for key in [&one_two, &two_one, &with_default] {
            assert_eq!(render(&lookup.value(key).unwrap()), "2", "{key}");
        }
        assert_eq!(render(&lookup.value(&set(&[("1", "true")])).unwrap()), "0");
        let domain = tree(&format!(
            "(store ((as const (Array (Array Int Bool) Bool)) false) {one_two} true)"
        ));
        let (default, entries) = array_entries(&domain).unwrap();
        assert_eq!(default, "false");
        assert_eq!(
            entries.keys().collect::<Vec<_>>(),
            [&canonical(&tree(&two_one))]
        );
    }

    #[test]
    fn a_set_of_sets_has_each_inner_set_once() {
        let outer = format!(
            "(store (store ((as const (Array (Array Int Bool) Bool)) false) {} true) {} true)",
            set(&[("1", "true"), ("2", "true")]),
            set(&[("2", "true"), ("1", "true"), ("1", "false"), ("1", "true")])
        );
        let mut entries = BTreeMap::new();
        assert!(!collect_array(&tree(&outer), &mut entries).unwrap());
        assert_eq!(entries.len(), 1, "{entries:?}");
        let first = canonical(&tree(&set(&[("1", "false"), ("1", "true")])));
        assert_eq!(first, canonical(&tree(&set(&[("1", "true")]))));
        let outermost = canonical(&tree(&set(&[("1", "true"), ("1", "false")])));
        assert_eq!(outermost, EMPTY);
    }

    #[test]
    fn a_lambda_compares_set_keys_by_value() {
        let one_two = set(&[("1", "true"), ("2", "true")]);
        let two_one = set(&[("2", "true"), ("1", "true")]);
        let lambda = tree(&format!(
            "(lambda ((x!1 (Array Int Bool))) (ite (= x!1 {one_two}) 2 0))"
        ));
        let lookup = ArrayLookup::new(&lambda);
        assert_eq!(render(&lookup.value(&two_one).unwrap()), "2");
        assert_eq!(render(&lookup.value(EMPTY).unwrap()), "0");
    }
}
