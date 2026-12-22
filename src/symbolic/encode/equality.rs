use super::*;
use std::cell::Cell;

const SMALL_COPIES: usize = 5;
const WRITE_MEASURE: usize = 500_000;
const COPIES_PER_STORE: usize = 80;

type Ranges<'r> = &'r dyn Fn(&ValueType, &core::Refinement) -> Option<Vec<String>>;

fn no_ranges(_: &ValueType, _: &core::Refinement) -> Option<Vec<String>> {
    None
}

pub(super) fn measure(copies: usize, stores: usize) -> usize {
    copies.saturating_mul(stores.saturating_add(copies / COPIES_PER_STORE))
}

fn most_copies() -> usize {
    let (mut low, mut high) = (0, WRITE_MEASURE);
    while low < high {
        let middle = low + (high - low).div_ceil(2);
        if measure(middle, 0) <= WRITE_MEASURE {
            low = middle;
        } else {
            high = middle - 1;
        }
    }
    low
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) enum Form {
    #[default]
    Small,
    All,
}

#[derive(Clone, Default)]
pub(super) struct EqualityBudget {
    form: Cell<Form>,
    copies: Cell<usize>,
    stores: Cell<usize>,
    finite_kept: Cell<usize>,
    estimate: Cell<Option<(usize, usize)>>,
}

impl EqualityBudget {
    pub(super) fn add_stores(&self, text: &str) {
        self.stores
            .set(self.stores.get() + text.matches("(store ").count());
    }

    pub(super) fn counts(&self) -> (usize, usize, usize) {
        (self.copies.get(), self.stores.get(), self.finite_kept.get())
    }

    pub(super) fn set_form(&self, form: Form) {
        self.form.set(form);
    }

    pub(super) fn choose(&self, estimate: Option<(usize, usize)>) -> Form {
        let form = match estimate {
            Some((copies, stores)) if measure(copies, stores) <= WRITE_MEASURE => Form::All,
            _ => Form::Small,
        };
        self.estimate.set(estimate);
        self.form.set(form);
        form
    }

    pub(super) fn log(&self) {
        if self.copies.get() + self.finite_kept.get() == 0 && self.estimate.get().is_none() {
            return;
        }
        let estimate = self
            .estimate
            .get()
            .map(|(copies, stores)| measure(copies, stores));
        let final_measure = measure(self.copies.get(), self.stores.get());
        let exceeded = self.form.get() == Form::All
            && estimate.is_some_and(|estimate| final_measure > estimate);
        #[cfg(feature = "counters")]
        assert!(
            !exceeded,
            "map equality measure {final_measure} is above its estimate {estimate:?}"
        );
        let (estimate_copies, estimate_stores) = self.estimate.get().unwrap_or_default();
        crate::observe::engine_event("map_equality_budget", || {
            serde_json::json!({
                "form": if self.form.get() == Form::All { "all" } else { "small" },
                "estimate_copies": estimate_copies,
                "estimate_stores": estimate_stores,
                "estimate_measure": estimate,
                "written_copies": self.copies.get(),
                "stores": self.stores.get(),
                "measure": final_measure,
                "estimate_exceeded": exceeded,
                "limit": WRITE_MEASURE,
                "finite_quantifiers_kept": self.finite_kept.get(),
            })
        });
    }
}

impl Encoder<'_> {
    pub(super) fn equal_refined(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        left: &str,
        right: &str,
    ) -> Result<String, String> {
        self.equal_under_keys(ty, refinement, left, right, 1)
    }

    pub(super) fn equal_under_keys(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        left: &str,
        right: &str,
        keys: usize,
    ) -> Result<String, String> {
        let budget = &self.equality_budget;
        let allowance = match budget.form.get() {
            Form::Small => SMALL_COPIES / keys.max(1),
            Form::All => most_copies(),
        };
        let mut copies = allowance;
        let mut finite_kept = 0;
        let ranges =
            |key: &ValueType, refinement: &core::Refinement| self.range_members(key, refinement);
        let text = equal_within(
            ty,
            refinement,
            left,
            right,
            self.model,
            self.list_bound,
            &mut copies,
            &mut finite_kept,
            &ranges,
        )?;
        budget.copies.set(budget.copies.get() + allowance - copies);
        budget
            .finite_kept
            .set(budget.finite_kept.get() + finite_kept);
        Ok(text)
    }
}

pub(super) fn ordered_equal(
    ty: &ValueType,
    left: &str,
    right: &str,
    model: &core::Model,
    list_bound: usize,
) -> Result<String, String> {
    equal_within(
        ty,
        &core::Refinement::None,
        left,
        right,
        model,
        list_bound,
        &mut 0,
        &mut 0,
        &no_ranges,
    )
}

#[allow(clippy::too_many_arguments)]
fn equal_within(
    ty: &ValueType,
    refinement: &core::Refinement,
    left: &str,
    right: &str,
    model: &core::Model,
    list_bound: usize,
    copies: &mut usize,
    finite_kept: &mut usize,
    ranges: Ranges,
) -> Result<String, String> {
    let none = core::Refinement::None;
    let (key_refinement, value_refinement, element_refinement) = match refinement {
        core::Refinement::Map(key, value) => (&**key, &**value, &none),
        core::Refinement::List(element) => (&none, &none, &**element),
        _ => (&none, &none, &none),
    };
    match ty {
        ValueType::Set(_) => Ok(format!("(= {left} {right})")),
        ValueType::List(element) => {
            let left_len = format!("({} {left})", list_length_selector(element));
            let right_len = format!("({} {right})", list_length_selector(element));
            let left_values = format!("({} {left})", list_values_selector(element));
            let right_values = format!("({} {right})", list_values_selector(element));
            let mut elements = Vec::with_capacity(list_bound);
            for index in 0..list_bound {
                let same = equal_within(
                    element,
                    element_refinement,
                    &format!("(select {left_values} {index})"),
                    &format!("(select {right_values} {index})"),
                    model,
                    list_bound,
                    copies,
                    finite_kept,
                    ranges,
                )?;
                elements.push(format!("(=> (< {index} {left_len}) {same})"));
            }
            Ok(and(&[
                format!("(= {left_len} {right_len})"),
                and(&elements),
            ]))
        }
        ValueType::Map(key, value) => {
            let left_domain = format!("({} {left})", map_domain_selector(key, value));
            let right_domain = format!("({} {right})", map_domain_selector(key, value));
            let values = map_values_selector(key, value);
            let range = ranges(key, key_refinement);
            let members = key_members(key, model, *copies)
                .or_else(|| range.clone().filter(|members| members.len() <= *copies));
            if let Some(members) = members {
                *copies -= members.len();
                let each = *copies / members.len().max(1);
                let mut present = Vec::with_capacity(members.len());
                for member in &members {
                    let mut share = each;
                    let same = equal_within(
                        value,
                        value_refinement,
                        &format!("(select ({values} {left}) {member})"),
                        &format!("(select ({values} {right}) {member})"),
                        model,
                        list_bound,
                        &mut share,
                        finite_kept,
                        ranges,
                    )?;
                    *copies -= each - share;
                    present.push(format!("(=> (select {left_domain} {member}) {same})"));
                }
                return Ok(and(&[
                    format!("(= {left_domain} {right_domain})"),
                    and(&present),
                ]));
            }
            let binder = format!("map_eq_{}", type_key(ty));
            let values_equal = equal_within(
                value,
                value_refinement,
                &format!("(select ({values} {left}) {binder})"),
                &format!("(select ({values} {right}) {binder})"),
                model,
                list_bound,
                copies,
                finite_kept,
                ranges,
            )?;
            if finite_key_count(key, model).is_some() || range.is_some() {
                *finite_kept += 1;
            }
            Ok(and(&[
                format!("(= {left_domain} {right_domain})"),
                format!(
                    "(forall (({binder} {})) (=> (select {left_domain} {binder}) {values_equal}))",
                    sort(key)?
                ),
            ]))
        }
        ValueType::Tuple(elements) => {
            let mut parts = Vec::with_capacity(elements.len());
            for (index, element) in elements.iter().enumerate() {
                let part = match refinement {
                    core::Refinement::Tuple(parts) => parts.get(index).unwrap_or(&none),
                    _ => &none,
                };
                parts.push(equal_within(
                    element,
                    part,
                    &format!("({} {left})", tuple_selector(ty, index)),
                    &format!("({} {right})", tuple_selector(ty, index)),
                    model,
                    list_bound,
                    copies,
                    finite_kept,
                    ranges,
                )?);
            }
            Ok(and(&parts))
        }
        ValueType::Record(owner) => {
            let record = &model.records[owner];
            let mut alternatives = Vec::with_capacity(record.constructors.len());
            for (constructor, fields) in &record.constructors {
                let constructor_name = record_constructor(*owner, constructor);
                let both = and(&[
                    format!("((_ is {constructor_name}) {left})"),
                    format!("((_ is {constructor_name}) {right})"),
                ]);
                let mut same_fields = Vec::with_capacity(fields.len());
                for (field, field_ty) in fields {
                    let left_field =
                        format!("({} {left})", record_selector(*owner, constructor, field));
                    let right_field =
                        format!("({} {right})", record_selector(*owner, constructor, field));
                    same_fields.push(if model.reaches_record(field_ty, *owner) {
                        recursive_field_equal(model, *owner, field_ty, &left_field, &right_field)?
                    } else {
                        equal_within(
                            field_ty,
                            &none,
                            &left_field,
                            &right_field,
                            model,
                            list_bound,
                            copies,
                            finite_kept,
                            ranges,
                        )?
                    });
                }
                let same_fields = and(&same_fields);
                alternatives.push(format!("(or (and {both} {same_fields}) (and (not ((_ is {constructor_name}) {left})) (not ((_ is {constructor_name}) {right}))))"));
            }
            Ok(and(&alternatives))
        }
        _ => Ok(format!("(= {left} {right})")),
    }
}

fn finite_key_count(ty: &ValueType, model: &core::Model) -> Option<usize> {
    match ty {
        ValueType::Bool => Some(2),
        ValueType::Enum(owner) => match model
            .definitions
            .iter()
            .find(|definition| definition.symbol == *owner)
            .map(|definition| &definition.kind)
        {
            Some(DefinitionKind::Enum(variants)) => Some(variants.len()),
            _ => None,
        },
        ValueType::Tuple(elements) if !elements.is_empty() => {
            elements.iter().try_fold(1usize, |count, element| {
                count.checked_mul(finite_key_count(element, model)?)
            })
        }
        _ => None,
    }
}

fn key_members(ty: &ValueType, model: &core::Model, limit: usize) -> Option<Vec<String>> {
    let members: Vec<String> = match ty {
        ValueType::Bool => vec!["false".into(), "true".into()],
        ValueType::Enum(owner) => {
            let Some(DefinitionKind::Enum(variants)) = model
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
        ValueType::Tuple(elements) if !elements.is_empty() => {
            let mut rows = vec![String::new()];
            for element in elements.iter() {
                let choices = key_members(element, model, limit)?;
                if rows.len().checked_mul(choices.len())? > limit {
                    return None;
                }
                rows = rows
                    .iter()
                    .flat_map(|row| choices.iter().map(move |choice| format!("{row} {choice}")))
                    .collect();
            }
            rows.into_iter()
                .map(|row| format!("({}{row})", tuple_constructor(ty)))
                .collect()
        }
        _ => return None,
    };
    (members.len() <= limit).then_some(members)
}

pub(super) fn ordered_less(
    ty: &ValueType,
    left: &str,
    right: &str,
    model: &core::Model,
    list_bound: usize,
) -> Result<String, String> {
    match ty {
        ValueType::Int => Ok(format!("(< {left} {right})")),
        ValueType::Bool => Ok(format!("(and (not {left}) {right})")),
        ValueType::Enum(owner) => {
            let Some(DefinitionKind::Enum(variants)) = model
                .definitions
                .iter()
                .find(|definition| definition.symbol == *owner)
                .map(|definition| &definition.kind)
            else {
                return Err("enum definition is missing".into());
            };
            let clauses = variants
                .iter()
                .enumerate()
                .map(|(index, variant)| {
                    let later = variants[index + 1..]
                        .iter()
                        .map(|later| format!("(= {right} {})", enum_value(*owner, later)))
                        .collect::<Vec<_>>();
                    and(&[
                        format!("(= {left} {})", enum_value(*owner, variant)),
                        or(&later),
                    ])
                })
                .collect::<Vec<_>>();
            Ok(or(&clauses))
        }
        ValueType::Record(owner) => {
            let record = &model.records[owner];
            debug_assert!(!record.is_message());
            let constructor = record
                .constructors
                .first_key_value()
                .expect("record constructor")
                .0;
            let fields = record
                .fields
                .iter()
                .map(|(field, field_type)| {
                    let selector = record_selector(*owner, constructor, field);
                    (
                        field_type.clone(),
                        format!("({selector} {left})"),
                        format!("({selector} {right})"),
                    )
                })
                .collect::<Vec<_>>();
            lexicographic_less(&fields, model, list_bound)
        }
        ValueType::Tuple(types) => {
            let fields = types
                .iter()
                .enumerate()
                .map(|(position, field_type)| {
                    (
                        field_type.clone(),
                        format!("({} {left})", tuple_selector(ty, position)),
                        format!("({} {right})", tuple_selector(ty, position)),
                    )
                })
                .collect::<Vec<_>>();
            lexicographic_less(&fields, model, list_bound)
        }
        _ => unreachable!("checker admits only ordered values"),
    }
}

pub(super) fn lexicographic_less(
    fields: &[(ValueType, String, String)],
    model: &core::Model,
    list_bound: usize,
) -> Result<String, String> {
    let mut equal_prefix = "true".to_string();
    let mut clauses = Vec::with_capacity(fields.len());
    for (field_type, left, right) in fields {
        clauses.push(and(&[
            equal_prefix.clone(),
            ordered_less(field_type, left, right, model, list_bound)?,
        ]));
        equal_prefix = and(&[
            equal_prefix,
            ordered_equal(field_type, left, right, model, list_bound)?,
        ]);
    }
    Ok(or(&clauses))
}
