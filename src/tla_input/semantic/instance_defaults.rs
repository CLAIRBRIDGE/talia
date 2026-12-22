use super::{bind::BinderPass, graph::*, language, source::ModuleId};
use crate::tla_input::{
    ast::{Expr, Kind},
    raw::SourceSpan,
};

impl BinderPass<'_> {
    pub(super) fn default_expression(
        &mut self,
        owner: ModuleId,
        site: ScopeId,
        name: &str,
        callee: ResolvedCallee,
        span: &SourceSpan,
    ) -> ActualValue {
        let value = Expr::new(Kind::Name(name.into(), Vec::new()), span.at.clone());
        let id = self.node(
            owner,
            site,
            span.clone(),
            "Name".into(),
            Some(value),
            Coverage::Exact,
        );
        self.out.expressions[id.0].occurrence = Some(OccurrenceBinding::Bound(callee));
        let (kind, arity) = match callee {
            ResolvedCallee::Source(s) => (self.out.symbol(s).kind, self.out.symbol(s).arity),
            ResolvedCallee::Language(s) => (SymbolKind::Operator, language::arity(s)),
        };
        let message = if kind == SymbolKind::Instance {
            Some("Module instance identifier where operator should be.".into())
        } else if arity > 0 && arity != usize::MAX {
            match kind {
                SymbolKind::Constant | SymbolKind::Variable => {
                    Some("Operator used with the wrong number of arguments.".into())
                }
                SymbolKind::Operator | SymbolKind::Statement => Some(format!(
                    "Wrong number of arguments (0) given to operator '{name}', \nwhich requires {arity} arguments."
                )),
                SymbolKind::Formal | SymbolKind::Bound | SymbolKind::Instance => None,
            }
        } else {
            None
        };
        if let Some(message) = message {
            self.error(ScopeRule::S10, message, span);
        }
        ActualValue::Expression(id)
    }
}
