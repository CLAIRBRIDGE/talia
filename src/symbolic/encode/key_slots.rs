use super::*;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct KeySlots {
    pub(super) slots: BTreeMap<String, String>,
    rows: BTreeMap<String, Self>,
    row_lineage: bool,
}

pub(super) fn nested_map(ty: &ValueType) -> bool {
    supports_slots(ty)
        && matches!(ty, ValueType::Map(_, value) if matches!(value.as_ref(), ValueType::Map(..)))
}

pub(super) fn supports_slots(ty: &ValueType) -> bool {
    matches!(ty, ValueType::Map(key, value)
        if **key == ValueType::Int
            && (!matches!(value.as_ref(), ValueType::Map(..)) || supports_slots(value)))
}

pub(super) fn plain_map_refinement(ty: &ValueType) -> bool {
    match ty {
        ValueType::Map(key, value) if **key == ValueType::Int => plain_map_refinement(value),
        ValueType::Int | ValueType::Bool | ValueType::Enum(_) => true,
        _ => false,
    }
}

fn when(condition: &str, active: &str) -> String {
    match (condition, active) {
        ("false", _) | (_, "false") => "false".into(),
        ("true", other) | (other, "true") => other.into(),
        (a, b) if a == b => a.into(),
        (a, b) => format!("(and {a} {b})"),
    }
}

fn either(a: &str, b: &str) -> String {
    match (a, b) {
        ("true", _) | (_, "true") => "true".into(),
        ("false", other) | (other, "false") => other.into(),
        (a, b) if a == b => a.into(),
        (a, b) => format!("(or {a} {b})"),
    }
}

fn literal(key: &str) -> Option<String> {
    smt_decimal(key).ok().map(|n| decimal_to_smt(&n))
}

impl KeySlots {
    pub(super) fn is_nested(&self, element: &ValueType) -> bool {
        self.row_lineage || matches!(element, ValueType::Map(..))
    }

    pub(super) fn insert(&mut self, key: &str, active: &str) {
        if active != "false" {
            self.slots
                .entry(key.into())
                .and_modify(|old| *old = either(old, active))
                .or_insert_with(|| active.into());
        }
    }

    pub(super) fn row(&self, key: &str) -> Option<&Self> {
        self.rows.get(&literal(key)?)
    }

    pub(super) fn selected(&self, key: &str) -> Option<Self> {
        let mut fact = self.row(key)?.clone();
        fact.row_lineage = true;
        Some(fact)
    }

    pub(super) fn empty_row_slots<'a>(&mut self, keys: impl IntoIterator<Item = &'a str>) {
        self.rows.extend(
            keys.into_iter()
                .filter_map(literal)
                .map(|k| (k, Self::default())),
        );
    }

    pub(super) fn write(&mut self, keys: &[&str], value: Option<&Self>, fixed: bool, active: &str) {
        let [key, rest @ ..] = keys else {
            return;
        };
        if !fixed {
            self.insert(key, active);
        }
        let known = literal(key);
        self.rows.retain(|label, row| {
            let at = match &known {
                Some(key) if key != label => return true,
                Some(_) => active.into(),
                None => when(active, &format!("(= {key} {label})")),
            };
            if at == "false" {
                return true;
            }
            let updated = match rest {
                [] => {
                    let Some(value) = value else { return false };
                    value.clone()
                }
                [inner] => {
                    let mut updated = row.clone();
                    updated.write(&[inner], value, false, "true");
                    updated
                }
                _ => return false,
            };
            *row = Self::choose(&at, &updated, row);
            true
        });
    }

    pub(super) fn choose(condition: &str, yes: &Self, no: &Self) -> Self {
        if condition == "true" || yes == no {
            return yes.clone();
        }
        if condition == "false" {
            return no.clone();
        }
        let not = format!("(not {condition})");
        let mut result = Self {
            row_lineage: yes.row_lineage || no.row_lineage,
            ..Self::default()
        };
        for (key, present) in &yes.slots {
            if no.slots.get(key) == Some(present) {
                result.insert(key, present);
            } else {
                result.insert(key, &when(condition, present));
            }
        }
        for (key, present) in &no.slots {
            if yes.slots.get(key) != Some(present) {
                result.insert(key, &when(&not, present));
            }
        }
        for (key, row) in &yes.rows {
            if let Some(other) = no.rows.get(key) {
                result
                    .rows
                    .insert(key.clone(), Self::choose(condition, row, other));
            }
        }
        result
    }

    pub(super) fn slots_rebind(&mut self, wrap: &impl Fn(&str) -> String) {
        let old = std::mem::take(&mut self.slots);
        for (key, condition) in old {
            self.insert(&wrap(&key), &wrap(&condition));
        }
        for row in self.rows.values_mut() {
            row.slots_rebind(wrap);
        }
    }
}

impl Encoder<'_> {
    pub(super) fn range_members(
        &self,
        key: &ValueType,
        refinement: &core::Refinement,
    ) -> Option<Vec<String>> {
        if !listed_by_terms(key) {
            return None;
        }
        let terms = self.finite_terms(key, refinement).ok().flatten()?;
        Some(terms.into_iter().map(|term| term.text).collect())
    }

    pub(super) fn declared_refinement(&self, id: ExprId) -> core::Refinement {
        match &self.model.expression(id).kind {
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => self
                .model
                .refinements
                .get(symbol)
                .cloned()
                .unwrap_or_default(),
            ExprKind::Index(map, _) => value_refinement(&self.declared_refinement(*map)),
            _ => core::Refinement::None,
        }
    }

    pub(super) fn comparable_slots(&self, ty: &ValueType, text: &str) -> Option<&KeySlots> {
        self.slots_for(text)
            .filter(|f| f.row_lineage || nested_map(ty))
    }

    pub(super) fn slots_for(&self, text: &str) -> Option<&KeySlots> {
        if !self.finite_nested_keys {
            return None;
        }
        self.expression_scope
            .as_ref()
            .and_then(|scope| scope.key_slots.get(text))
            .or_else(|| self.key_slots.get(text))
    }

    pub(super) fn remember_slots(&mut self, text: &str, fact: Option<KeySlots>) {
        if self.finite_nested_keys
            && let Some(fact) = fact
        {
            let slots = if let Some(scope) = &mut self.expression_scope {
                &mut scope.key_slots
            } else {
                &mut self.key_slots
            };
            slots.insert(text.into(), fact);
        }
    }

    pub(super) fn compare_slots(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        left: &str,
        right: &str,
        facts: &KeySlots,
    ) -> Result<String, String> {
        self.slots_under(ty, refinement, left, right, facts, 1)
    }

    fn slots_under(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        left: &str,
        right: &str,
        facts: &KeySlots,
        above: usize,
    ) -> Result<String, String> {
        let ValueType::Map(key, element) = ty else {
            return self.equal_refined(ty, refinement, left, right);
        };
        let inner = value_refinement(refinement);
        let domain = map_domain_selector(key, element);
        let values = map_values_selector(key, element);
        let mut terms = vec![format!("(= ({domain} {left}) ({domain} {right}))")];
        let keys = above.saturating_mul(facts.slots.len());
        for (key, active) in &facts.slots {
            let a = format!("(select ({values} {left}) {key})");
            let b = format!("(select ({values} {right}) {key})");
            let equal = if let Some(row) = facts.row(key) {
                self.slots_under(element, &inner, &a, &b, row, keys)?
            } else {
                self.equal_under_keys(element, &inner, &a, &b, keys)?
            };
            terms.push(if active == "true" {
                equal
            } else {
                format!("(=> {active} {equal})")
            });
        }
        Ok(and(&terms))
    }
}

pub(super) fn listed_by_terms(ty: &ValueType) -> bool {
    match ty {
        ValueType::Int => true,
        ValueType::Tuple(elements) => elements.iter().any(listed_part),
        _ => false,
    }
}

fn listed_part(ty: &ValueType) -> bool {
    match ty {
        ValueType::Int | ValueType::Set(_) => true,
        ValueType::Tuple(elements) => elements.iter().any(listed_part),
        _ => false,
    }
}

pub(super) fn holds_set(ty: &ValueType) -> bool {
    match ty {
        ValueType::Set(_) => true,
        ValueType::Tuple(elements) => elements.iter().any(holds_set),
        _ => false,
    }
}

pub(super) fn value_refinement(refinement: &core::Refinement) -> core::Refinement {
    match refinement {
        core::Refinement::Map(_, value) => (**value).clone(),
        _ => core::Refinement::None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn nested() -> KeySlots {
        let mut rows = KeySlots::default();
        rows.empty_row_slots(["1", "2"]);
        rows.insert("1", "true");
        rows.insert("2", "true");
        let mut row = KeySlots::default();
        row.insert("3", "true");
        rows.write(&["1"], Some(&row), true, "true");
        rows.write(&["2"], Some(&row), true, "true");
        rows
    }

    #[test]
    fn symbolic_outer_write_changes_only_the_selected_row() {
        let mut rows = nested();
        rows.write(&["i", "4"], None, true, "true");
        assert_eq!(rows.row("1").unwrap().slots["4"], "(= i 1)");
        assert_eq!(rows.row("2").unwrap().slots["4"], "(= i 2)");
        assert_eq!(rows.row("1").unwrap().slots["3"], "true");
        assert_eq!(
            rows.slots.keys().map(String::as_str).collect::<Vec<_>>(),
            ["1", "2"]
        );
        assert!(rows.selected("9").is_none());
    }

    #[test]
    fn unproved_selection_does_not_inherit_a_default_row() {
        let mut rows = nested();
        let mut row = KeySlots::default();
        row.insert("4", "true");
        rows.write(&["2"], Some(&row), true, "true");
        assert_eq!(rows.selected("2").unwrap().slots["4"], "true");
        assert!(rows.selected("i").is_none());
        assert!(rows.selected("9").is_none());
    }

    #[test]
    fn actual_join_does_not_give_a_proposed_write_its_keys() {
        let start = nested();
        let mut taken = start.clone();
        taken.write(&["1", "4"], None, true, "true");
        let mut proposed = start.clone();
        proposed.write(&["1", "5"], None, true, "true");
        let actual = KeySlots::choose("took", &taken, &start);
        assert_eq!(actual.row("1").unwrap().slots["4"], "took");
        assert!(!actual.row("1").unwrap().slots.contains_key("5"));
        assert_eq!(proposed.row("1").unwrap().slots["5"], "true");
        assert!(!proposed.row("1").unwrap().slots.contains_key("4"));
    }
}
