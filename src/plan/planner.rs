use super::*;

pub fn jobs(model: &Checked) -> Result<Vec<Job>> {
    jobs_with_tlc_symmetry(model, true, false)
}

pub(crate) fn jobs_with_tlc_symmetry(
    model: &Checked,
    emit_tlc_symmetry: bool,
    string_overrides: bool,
) -> Result<Vec<Job>> {
    Planner {
        string_overrides,
        ..planner(model, emit_tlc_symmetry)
    }
    .jobs()
    .map_err(|mut error| {
        error.message = model.names.translate_text(&error.message);
        error
    })
}

pub(super) fn planner(model: &Checked, emit_tlc_symmetry: bool) -> Planner<'_> {
    Planner {
        model,
        emit_tlc_symmetry,
        string_overrides: false,
        names: model
            .declarations
            .iter()
            .map(|d| (d.name.clone(), global_name(d)))
            .collect(),
        step_names: crate::check::step_names(&model.declarations, &model.names),
    }
}

pub(super) struct Planner<'a> {
    pub(super) model: &'a Checked,
    pub(super) emit_tlc_symmetry: bool,
    pub(super) string_overrides: bool,
    pub(super) names: BTreeMap<String, String>,
    pub(super) step_names: BTreeSet<String>,
}

impl Planner<'_> {
    pub(super) fn input_name(&self, scenario: &str, parameter: &str) -> String {
        input_name(self.model, scenario, parameter)
    }

    pub(super) fn config_value(
        &self,
        e: &Expr,
        symmetric_enums: &BTreeSet<&str>,
    ) -> Result<String> {
        match &e.kind {
            ExprKind::Int(n) => Ok(n.clone()),
            ExprKind::Bool(b) => Ok(if *b { "TRUE" } else { "FALSE" }.into()),
            ExprKind::String(v) => Ok(quote(v)),
            ExprKind::Name(n) if self.model.constructors.contains_key(n) => {
                let owner = &self.model.constructors[n];
                if symmetric_enums.contains(owner.as_str()) {
                    Ok(symmetry_model_value(self.model, owner, n))
                } else {
                    Ok(quote(&format!("{owner}.{n}")))
                }
            }
            ExprKind::Unary(op, v) if op == "-" => {
                if let ExprKind::Int(n) = &v.kind {
                    Ok(format!("-{n}"))
                } else {
                    Err(e
                        .span
                        .error("scenario values must be literals"))
                }
            }
            ExprKind::Call(callee, values)
                if crate::check::call_name(callee).as_deref() == Some("set.empty")
                    && values.is_empty() =>
            {
                Ok("{}".into())
            }
            ExprKind::Call(callee, values)
                if crate::check::call_name(callee).as_deref() == Some("set.of") =>
            {
                Ok(format!(
                    "{{{}}}",
                    values
                        .iter()
                        .map(|value| self.config_value(value, symmetric_enums))
                        .collect::<Result<Vec<_>>>()?
                        .join(", ")
                ))
            }
            ExprKind::Tuple(values) => Ok(format!(
                "<<{}>>",
                values
                    .iter()
                    .map(|value| self.config_value(value, symmetric_enums))
                    .collect::<Result<Vec<_>>>()?
                    .join(", ")
            )),
            ExprKind::Call(callee, values)
                if matches!(
                    crate::check::call_name(callee).as_deref(),
                    Some("list.empty" | "list.of")
                ) =>
            {
                Ok(format!(
                    "<<{}>>",
                    values
                        .iter()
                    .map(|value| self.config_value(value, symmetric_enums))
                        .collect::<Result<Vec<_>>>()?
                        .join(", ")
                ))
            }
            ExprKind::Record {
                copy: None, fields, ..
            } => Ok(format!(
                "[{}]",
                fields
                    .iter()
                    .map(|(name, value, _)| Ok(format!("{name} |-> {}", self.config_value(value, symmetric_enums)?)))
                    .collect::<Result<Vec<_>>>()?
                    .join(", ")
            )),
            _ => Err(e.span.error(
                "scenario values must be literals: integer, Boolean, string, enum, tuple, set, list, map, or record",
            )),
        }
    }
}
