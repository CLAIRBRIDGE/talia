use super::*;

#[derive(Default)]
pub(crate) struct PickRanks {
    pub(crate) strings: HashMap<String, usize>,
    pub(crate) fields: HashMap<String, usize>,
    pub(crate) enums: HashMap<String, usize>,
}

pub(crate) fn pick_ranks(checked: &Checked, model: &crate::backend::core::Model) -> PickRanks {
    let model_values = crate::plan::tlc_model_values(checked);
    let configured: HashMap<&str, usize> = (model_values.iter().enumerate())
        .map(|(rank, name)| (name.as_str(), rank))
        .collect();
    let mut enums = HashMap::default();
    for (enum_name, constructors) in &checked.enums {
        for constructor in constructors {
            let value = crate::plan::symmetry_model_value(checked, enum_name, constructor);
            enums.insert(
                format!("{enum_name}.{constructor}"),
                configured[value.as_str()],
            );
        }
    }
    let names = if crate::plan::name_order::observable(model) {
        (crate::plan::name_order::name_order(checked, model)
            .ranks()
            .into_iter())
        .collect::<HashMap<_, _>>()
    } else {
        HashMap::default()
    };
    PickRanks {
        strings: names.clone(),
        fields: names,
        enums,
    }
}
