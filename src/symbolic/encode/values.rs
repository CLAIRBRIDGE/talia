use super::*;

pub(super) fn default_value(ty: &ValueType, model: &core::Model) -> Result<String, String> {
    default_value_memo(
        ty,
        model,
        &mut std::collections::BTreeMap::new(),
        &mut Vec::new(),
    )
}

fn default_value_memo(
    ty: &ValueType,
    model: &core::Model,
    memo: &mut std::collections::BTreeMap<(ValueType, Vec<SymbolId>), Result<String, String>>,
    path: &mut Vec<SymbolId>,
) -> Result<String, String> {
    let key = (ty.clone(), path.clone());
    if let Some(value) = memo.get(&key) {
        return value.clone();
    }
    let result = (|| match ty {
        ValueType::Int => Ok("0".into()),
        ValueType::Bool => Ok("false".into()),
        ValueType::Enum(owner) => {
            let DefinitionKind::Enum(variants) = model
                .definitions
                .iter()
                .find(|definition| definition.symbol == *owner)
                .map(|definition| &definition.kind)
                .ok_or("enum definition is missing")?
            else {
                unreachable!()
            };
            variants
                .first()
                .map(|variant| enum_value(*owner, variant))
                .ok_or("enum has no variants".into())
        }
        ValueType::Record(owner) => {
            let record = &model.records[owner];
            let constructor = model.value_constructor(*owner, path).ok_or_else(|| {
                format!(
                    "not supported on the symbolic engine (Z3) yet: the record {} has no finite value",
                    model.symbol(*owner).source_name
                )
            })?;
            let fields = &record.constructors[constructor];
            let constructor = record_constructor(*owner, constructor);
            if fields.is_empty() {
                return Ok(constructor);
            }
            path.push(*owner);
            let values = fields
                .iter()
                .map(|(_, ty)| default_value_memo(ty, model, memo, path))
                .collect::<Result<Vec<_>, _>>();
            path.pop();
            Ok(format!("({constructor} {})", values?.join(" ")))
        }
        ValueType::Tuple(values) => Ok(format!(
            "({} {})",
            tuple_constructor(ty),
            values
                .iter()
                .map(|ty| default_value_memo(ty, model, memo, path))
                .collect::<Result<Vec<_>, _>>()?
                .join(" ")
        )),
        ValueType::Set(value) => Ok(format!("((as const (Array {} Bool)) false)", sort(value)?)),
        ValueType::Map(key, value) => Ok(format!(
            "({} ((as const (Array {} {})) {}) ((as const (Array {} Bool)) false) 0)",
            map_constructor(key, value),
            sort(key)?,
            sort(value)?,
            default_value_memo(value, model, memo, path)?,
            sort(key)?
        )),
        ValueType::List(value) => Ok(list_term_from_text(
            value,
            &[],
            &default_value_memo(value, model, memo, path)?,
        )),
        _ => Err(format!(
            "not supported on --engine symbolic yet: default for {ty:?}"
        )),
    })();
    memo.insert(key, result.clone());
    result
}

pub(super) fn pattern_condition(pattern: &Pattern, value: &str) -> String {
    match pattern {
        Pattern::Bool(expected) => format!("(= {value} {expected})"),
        Pattern::Enum { owner, variant } => format!("(= {value} {})", enum_value(*owner, variant)),
        Pattern::Record {
            owner, constructor, ..
        } => format!(
            "((_ is {}) {value})",
            record_constructor(*owner, constructor)
        ),
        Pattern::Tuple { .. } => "true".into(),
        Pattern::Otherwise => "true".into(),
    }
}

impl Encoder<'_> {
    pub(super) fn cached_default(&self, ty: &ValueType) -> Result<String, String> {
        if let Some(value) = self.default_cache.borrow().get(ty) {
            return value.clone();
        }
        let value = default_value(ty, self.model);
        self.default_cache
            .borrow_mut()
            .insert(ty.clone(), value.clone());
        value
    }
    pub(super) fn cached_sort(&self, ty: &ValueType) -> Result<String, String> {
        cached_sort(&self.sort_cache, ty)
    }
}

pub(super) fn cached_sort(
    cache: &std::cell::RefCell<BTreeMap<ValueType, Result<String, String>>>,
    ty: &ValueType,
) -> Result<String, String> {
    if let Some(value) = cache.borrow().get(ty) {
        return value.clone();
    }
    let value = sort(ty);
    cache.borrow_mut().insert(ty.clone(), value.clone());
    value
}
