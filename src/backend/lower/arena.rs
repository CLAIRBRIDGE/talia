use super::*;

impl Lowering<'_> {
    pub(super) fn node(&mut self, kind: tla::Kind) -> TlaId {
        self.module.push(kind, &self.origin)
    }

    pub(super) fn apalache_variant_payload(
        &mut self,
        value: TlaId,
        constructor: &str,
    ) -> (TlaId, TlaId) {
        debug_assert!(self.apalache);
        let tag = self.node(tla::Kind::Literal(tla::Literal::String(
            constructor.to_owned(),
        )));
        let variant_tag = self.node(tla::Kind::Builtin(tla::Builtin::VariantTag));
        let actual = self.node(tla::Kind::Call(variant_tag, vec![value]));
        let get = self.node(tla::Kind::Builtin(tla::Builtin::VariantGetUnsafe));
        let payload = self.node(tla::Kind::Call(get, vec![tag, value]));
        (self.equal(actual, tag), payload)
    }

    pub(super) fn text(&mut self, value: String) -> TextId {
        let id = TextId(self.texts.len());
        self.texts.push(value);
        id
    }

    pub(super) fn args(&mut self, value: Vec<CoreExprId>) -> ArgsId {
        let id = ArgsId(self.arguments.len());
        self.arguments.push(value);
        id
    }

    pub(super) fn list(&mut self, value: Vec<TlaId>) -> NodesId {
        let id = NodesId(self.nodes.len());
        self.nodes.push(value);
        id
    }

    pub(super) fn special(&mut self, name: &str, ty: Option<ValueType>) -> SymbolId {
        let id = SymbolId(self.module.symbols.len());
        self.module.symbols.push(tla::Symbol {
            source_name: name.into(),
            generated_name: name.into(),
            origin: self.origin.clone(),
            ty,
            signature: None,
        });
        id
    }

    pub(super) fn fresh(&mut self, ty: ValueType) -> SymbolId {
        let name = format!("local_generated_{}", self.module.symbols.len());
        self.special(&name, Some(ty))
    }

    pub(super) fn define(
        &mut self,
        name: SymbolId,
        parameters: Vec<SymbolId>,
        value: TlaId,
        authored: bool,
        assume: bool,
    ) {
        self.module.definitions.push(tla::Definition {
            name,
            parameters,
            value,
            authored,
            assume,
        });
    }

    pub(super) fn message(&mut self, message: &str) -> TextId {
        let text = format!(
            "Talia {}:{}:{}: {message}",
            diagnostic_text(&self.origin.file),
            self.origin.line,
            self.origin.column
        );
        self.text(if self.apalache {
            tla_plain_text(&text)
        } else {
            tla_diagnostic_text(&text)
        })
    }
}
