use super::*;

impl Lowering<'_> {
    pub(super) fn typed_variant(
        &mut self,
        owner: SymbolId,
        constructor: &str,
        fields: Vec<(String, TlaId)>,
    ) -> TlaId {
        debug_assert!(self.apalache);
        let key = (owner, constructor.to_owned());
        let operator = match self.variant_operators.get(&key) {
            Some(operator) => *operator,
            None => {
                let declared = self.source.records[&owner].constructors[constructor].clone();
                debug_assert!(
                    declared
                        .iter()
                        .map(|(name, _)| name)
                        .eq(fields.iter().map(|(name, _)| name))
                );
                let ty = ValueType::Record(owner);
                let name = format!("TaliaVariant_{constructor}");
                let operator = self.special(&name, declared.is_empty().then(|| ty.clone()));
                let parameters = declared
                    .iter()
                    .map(|(_, ty)| self.fresh(ty.clone()))
                    .collect::<Vec<_>>();
                if !parameters.is_empty() {
                    self.module.symbols[operator.0].signature = Some(source::Signature {
                        parameters: parameters.clone(),
                        result: ty,
                        effect: source::Effect::at(source::Level::Constant),
                        type_parameters: vec![],
                    });
                }
                let payload = if parameters.is_empty() {
                    self.truth()
                } else {
                    let values = declared
                        .iter()
                        .zip(&parameters)
                        .map(|((name, _), parameter)| (name.clone(), self.name(*parameter)))
                        .collect();
                    self.node(tla::Kind::Record(values))
                };
                let tag = self.node(tla::Kind::Literal(tla::Literal::String(
                    constructor.to_owned(),
                )));
                let variant = self.node(tla::Kind::Builtin(tla::Builtin::Variant));
                let body = self.node(tla::Kind::Call(variant, vec![tag, payload]));
                self.define(operator, parameters, body, false, false);
                self.variant_operators.insert(key, operator);
                operator
            }
        };
        let function = self.name(operator);
        if fields.is_empty() {
            return function;
        }
        let values = fields.into_iter().map(|(_, value)| value).collect();
        self.node(tla::Kind::Call(function, values))
    }
}
