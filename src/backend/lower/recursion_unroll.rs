use super::*;

impl Lowering<'_> {
    pub(super) fn unroll_exhausted_operator(&mut self, function: SymbolId) -> SymbolId {
        let symbol = self.source.symbol(function).clone();
        let name = SymbolId(self.module.symbols.len());
        self.module.symbols.push(tla::Symbol {
            source_name: symbol.source_name.clone(),
            generated_name: format!("{}__unroll_exhausted_{}", symbol.generated_name, name.0),
            origin: self.origin.clone(),
            ty: symbol.ty.clone(),
            signature: symbol.signature.clone(),
        });
        let signature = symbol
            .signature
            .expect("a recursive function has a signature");
        let message = format!(
            "recursive unroll bound was exhausted for '{}'",
            symbol.source_name
        );
        let falsehood = self.falsehood();
        let message = self.message(&message);
        let assertion = self.assertion(falsehood, message);
        let fallback = self.default_value(&signature.result);
        let value = self.if_then_else(assertion, fallback, fallback);
        self.define(name, signature.parameters, value, false, false);
        name
    }

    pub(super) fn unrolled_copies(
        &self,
        argument: TlaId,
        ty: &ValueType,
        parameters: &[SymbolId],
    ) -> bool {
        let mut reads = vec![0usize; parameters.len()];
        let mut pending = vec![argument];
        let mut visited = 0usize;
        let mut arithmetic = true;
        while let Some(id) = pending.pop() {
            visited += 1;
            if visited > 10_000 {
                return true;
            }
            let mut kind = self.module.expressions[id.0].kind.clone();
            arithmetic &= matches!(
                kind,
                tla::Kind::Name(_)
                    | tla::Kind::Literal(_)
                    | tla::Kind::Unary(..)
                    | tla::Kind::Binary(..)
            );
            if let tla::Kind::Name(symbol) = kind
                && let Some(position) = parameters.iter().position(|p| *p == symbol)
            {
                reads[position] += 1;
            }
            super::sharing::children(&mut kind, |child| pending.push(*child));
        }
        let atomic = matches!(
            self.module.expressions[argument.0].kind,
            tla::Kind::Name(_) | tla::Kind::Literal(_)
        );
        let most = reads.into_iter().max().unwrap_or(0);
        let plain = arithmetic && matches!(ty, ValueType::Int);
        !atomic && (most > 1 || (most == 1 && !plain))
    }
}
