use super::*;
use crate::backend::core;

impl Encoder<'_> {
    pub(super) fn closed_refinement_fits(
        &self,
        refinement: &core::Refinement,
        value: &Constant,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Option<bool> {
        use core::Refinement as R;
        match (refinement, value) {
            (R::Range { .. }, Constant::Int(_)) => {
                self.constant_in_range(refinement, value, locals).ok()
            }
            (r @ (R::None | R::Set(_)), Constant::Set(_, values))
            | (r @ (R::None | R::List(_)), Constant::List(_, values)) => {
                let item = match r {
                    R::Set(item) | R::List(item) => item.as_ref(),
                    _ => &R::None,
                };
                let items_fit = all_decided(
                    values
                        .iter()
                        .map(|value| self.closed_refinement_fits(item, value, locals)),
                )?;
                Some(
                    items_fit
                        && (!matches!(value, Constant::List(..))
                            || values.len() <= self.list_bound),
                )
            }
            (r @ (R::Map(..) | R::None), Constant::Map(_, _, entries)) => {
                let (key, value) = match r {
                    R::Map(key, value) => (key.as_ref(), value.as_ref()),
                    _ => (&R::None, &R::None),
                };
                all_decided(entries.iter().map(|(k, v)| {
                    Some(
                        self.closed_refinement_fits(key, k, locals)?
                            & self.closed_refinement_fits(value, v, locals)?,
                    )
                }))
            }
            (R::Tuple(items), Constant::Tuple(values)) if items.len() == values.len() => {
                all_decided(
                    items
                        .iter()
                        .zip(values)
                        .map(|(item, value)| self.closed_refinement_fits(item, value, locals)),
                )
            }
            (R::None, Constant::Tuple(values)) => all_decided(
                values
                    .iter()
                    .map(|item| self.closed_refinement_fits(&R::None, item, locals)),
            ),
            (r @ (R::Constructors(_) | R::None), Constant::Record(owner, name, values)) => {
                let record = self.model.records.get(owner)?;
                let fields = record.constructors.get(name)?;
                let refinements = match r {
                    R::Constructors(refinements) => refinements.get(name)?,
                    _ => record.constructor_refinements.get(name)?,
                };
                if fields.len() != refinements.len() || fields.len() != values.len() {
                    return None;
                }
                all_decided(
                    fields
                        .iter()
                        .zip(refinements)
                        .map(|((field, _), refinement)| {
                            let (_, value) = values.iter().find(|(name, _)| name == field)?;
                            self.closed_refinement_fits(refinement, value, locals)
                        }),
                )
            }
            (R::None, Constant::Int(_) | Constant::Bool(_) | Constant::Enum(..)) => Some(true),
            _ => None,
        }
    }

    pub(super) fn push_range_site(
        &mut self,
        valid: String,
        closed: Option<bool>,
        span: Span,
        name: &str,
    ) {
        let condition = match closed {
            Some(true) => return,
            Some(false) => "true".into(),
            None if valid == "true" => return,
            None => format!("(not {valid})"),
        };
        self.errors.push(ErrorSite {
            condition,
            span,
            message: format!("{name} is outside its declared range"),
        });
    }

    pub(super) fn constant_ranges(&mut self, environment: &mut Environment) -> Result<(), String> {
        for definition in &self.model.definitions {
            let DefinitionKind::Value(body) = definition.kind else {
                continue;
            };
            let symbol = self.model.symbol(definition.symbol);
            let Some(refinement) = self.model.refinements.get(&definition.symbol) else {
                continue;
            };
            if symbol.kind != SymbolKind::Constant {
                continue;
            }
            let value = self.expr(body, 0, environment, "true")?;
            let ty = symbol.ty.clone().expect("const type");
            let valid =
                self.refinement_predicate(&ty, refinement, &value.text, 0, environment, "true")?;
            if valid == "true" {
                continue;
            }
            let mut locals = HashMap::new();
            let closed = self
                .constant(body, &mut locals)
                .ok()
                .and_then(|value| self.closed_refinement_fits(refinement, &value, &mut locals));
            let span = self
                .first_range_origin(&ty, refinement)
                .unwrap_or_else(|| symbol.origin.clone());
            self.push_range_site(valid, closed, span, &symbol.source_name);
        }
        Ok(())
    }
}

fn all_decided(mut items: impl Iterator<Item = Option<bool>>) -> Option<bool> {
    items.try_fold(true, |valid, item| Some(valid & item?))
}
