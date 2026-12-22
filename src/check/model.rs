use super::*;

pub struct Checked {
    pub(super) binding_names: BTreeMap<String, String>,
    pub(super) source_types: type_keys::SourceTypes,
    pub(super) resolved_builtins: BTreeMap<Span, String>,
    pub(crate) guard_calls: BTreeSet<Span>,
    pub(super) resolved_calls: BTreeMap<Span, String>,
    pub(super) authored_calls: BTreeSet<Span>,
    pub(crate) map_key_spans: BTreeMap<Span, Vec<Span>>,
    pub(crate) authored_declarations: Vec<Decl>,
    pub declarations: Vec<Decl>,
    pub types: Types,
    pub globals: BTreeMap<String, Ty>,
    pub generic_functions: BTreeMap<String, Vec<String>>,
    pub constructors: BTreeMap<String, String>,
    pub enums: BTreeMap<String, Vec<String>>,
    pub records: BTreeMap<String, Record>,
    pub order: Vec<usize>,
    pub names: crate::modules::NameTable,
    pub(super) enabled_uses: Vec<(Option<String>, String, Span)>,
    pub(super) prime_rewrites: Vec<PrimeRewrite>,
    pub(super) precedence_rewrites: Vec<precedence::PrecedenceRewrite>,
    pub(super) implicit_calls: Vec<ImplicitCall>,
    pub(super) implicit_call_indices: BTreeMap<Span, usize>,
    pub assertions: Vec<Assertion>,
    pub symmetries: Vec<SymmetryScenario>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymmetrySet {
    pub name: String,
    pub enum_name: String,
    pub constructors: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymmetryScenario {
    pub spec: String,
    pub scenario: String,
    pub source: Span,
    pub group_size: u64,
    pub sets: Vec<SymmetrySet>,
}

#[derive(Clone, Debug)]
pub struct Record {
    pub constructor: String,
    pub fields: Vec<(String, Ty)>,
    pub constructors: BTreeMap<String, Vec<(String, Ty)>>,
    pub constructor_annotations: BTreeMap<String, Vec<(String, Option<TypeSyntax>)>>,
}

impl Record {
    pub fn is_message(&self) -> bool {
        self.constructors.len() > 1
    }

    pub fn constructor_fields(&self, constructor: &str) -> Option<&[(String, Ty)]> {
        self.constructors.get(constructor).map(Vec::as_slice)
    }
}

impl Checked {
    pub(super) fn implicit_call(&self, span: &Span) -> Option<&ImplicitCall> {
        self.implicit_call_indices.get(span).map(|index| {
            let call = &self.implicit_calls[*index];
            debug_assert_eq!(&call.span, span);
            call
        })
    }
    pub(crate) fn binding_name<'a>(&'a self, name: &'a str) -> &'a str {
        self.binding_names
            .get(name)
            .map(String::as_str)
            .unwrap_or(name)
    }
    pub(crate) fn source_type(&self, expression: &Expr) -> Option<Ty> {
        self.source_types.get(&expression.span).copied()
    }
    pub(crate) fn resolved_builtin(&self, expression: &Expr) -> Option<&str> {
        self.resolved_builtins
            .get(&expression.span)
            .map(String::as_str)
    }
    pub(crate) fn authored_call(&self, expression: &Expr) -> bool {
        self.authored_calls.contains(&expression.span)
    }
    pub(crate) fn resolved_call(&self, expression: &Expr) -> Option<&str> {
        self.resolved_calls
            .get(&expression.span)
            .map(String::as_str)
    }
    #[cfg(feature = "native")]
    pub(crate) fn display_expression(&self, expression: &Expr) -> String {
        let mut text = crate::structure::expression_text(expression);
        let mut bindings = self.binding_names.iter().collect::<Vec<_>>();
        bindings.sort_by_key(|(generated, _)| std::cmp::Reverse(generated.len()));
        for (generated, authored) in bindings {
            text = text.replace(generated, authored);
        }
        text.replace("$enabled$", "G_")
    }
}

#[derive(Clone, Debug)]
pub(crate) struct ImplicitCall {
    pub name: String,
    pub function_type: Ty,
    pub span: Span,
}
