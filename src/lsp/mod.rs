mod formatting;
mod names_rename;
mod project;
mod requests;

mod protocol;
pub use protocol::run;
use protocol::{document_uri, initialize_result, path_to_uri, request_position, uri_to_path};
mod analysis;
use analysis::{diagnostic_json, source_from_document, synthetic_diagnostic};
mod positions;
use positions::{
    byte_to_utf16, find_word, is_code_byte, is_word, range_offsets, range_span, token_at,
    utf16_to_byte,
};
mod semantic;
use semantic::{declaration_detail, declaration_token, semantic_tokens_for_source, symbol_kind};
mod navigation;
mod occurrences;
use navigation::{definition_token, global_target, source_declaration, target_at};
mod hover;
use hover::{hover_text, operator_hover};

pub(crate) mod json;

use crate::{
    ast::{self, Decl, DeclKind, Outcome, Span},
    backend::{
        core::{ActionKind, ExprKind, Literal, Model, SymbolId, SymbolKind, ValueType},
        resolve,
    },
    check::{self, Checked},
    modules, parser,
};
use json::Value;
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, BufRead, BufReader, BufWriter, Write},
    path::{Path, PathBuf},
};

pub const LANGUAGE_KEYWORDS: &[&str] = &[
    "action",
    "always",
    "assume",
    "assert",
    "case",
    "choose",
    "const",
    "derived",
    "decreases",
    "env",
    "eventually",
    "fair",
    "False",
    "fn",
    "for",
    "use",
    "as",
    "pub",
    "if",
    "in",
    "init",
    "inst",
    "invariant",
    "let",
    "notin",
    "else",
    "next",
    "param",
    "reach",
    "refines",
    "require",
    "requires",
    "scenario",
    "spec",
    "state",
    "step",
    "symmetric",
    "unreachable",
    "temporal",
    "True",
    "type",
    "update",
    "when",
];

pub const LANGUAGE_OPERATORS: &[&str] = &[
    "notin",
    "|->",
    "<=>",
    "=>",
    "->",
    "==",
    "!=",
    "<=",
    ">=",
    "&&",
    "||",
    "??",
    "..",
    "=",
    "|",
    "<",
    ">",
    "+",
    "-",
    "*",
    "//",
    "%",
    "^",
    "!",
    "?",
    "union",
    "intersect",
    "subseteq",
    "in",
];

#[derive(Clone)]
struct Document {
    uri: String,
    path: PathBuf,
    text: String,
    parsed: std::cell::OnceCell<ast::Result<Vec<Decl>>>,
}

#[derive(Clone)]
struct SourceFile {
    index: std::cell::OnceCell<std::rc::Rc<TextIndex>>,
    uri: String,
    key: String,
    text: String,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Position {
    line: usize,
    character: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Range {
    start: Position,
    end: Position,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Diagnostic {
    range: Range,
    severity: u8,
    source: &'static str,
    message: String,
    #[serde(rename = "relatedInformation", skip_serializing_if = "Vec::is_empty")]
    related_information: Vec<Related>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Related {
    location: RelatedLocation,
    message: String,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct RelatedLocation {
    uri: String,
    range: Range,
}

#[derive(Serialize)]
struct MarkupContent {
    kind: &'static str,
    value: String,
}

#[derive(Serialize)]
struct Hover {
    contents: MarkupContent,
    range: Range,
}

#[derive(Serialize)]
struct Location {
    uri: String,
    range: Range,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct DocumentSymbol {
    name: String,
    detail: String,
    kind: u8,
    range: Range,
    selection_range: Range,
}

#[derive(Serialize)]
struct SemanticTokens {
    data: Vec<u32>,
}

#[derive(Serialize)]
struct TextEdit {
    range: Range,
    #[serde(rename = "newText")]
    new_text: String,
}

#[derive(Serialize)]
struct WorkspaceEdit {
    changes: BTreeMap<String, Vec<TextEdit>>,
}

#[derive(Serialize)]
struct CodeAction {
    title: &'static str,
    kind: &'static str,
    edit: WorkspaceEdit,
}

struct Analysis {
    lookup: navigation::Lookup,
    checked: std::rc::Rc<Checked>,
    model: Model,
    sources: BTreeMap<String, SourceFile>,
}

#[derive(Clone)]
struct Token {
    text: String,
    start: usize,
    end: usize,
}

#[derive(Clone)]
enum Target {
    Symbol(SymbolId),
    Constructor(SymbolId, String),
    Field(SymbolId, String),
    Let(String, usize, usize, ValueType),
}

struct Server<W: Write> {
    load_cache: std::rc::Rc<modules::LoadCache>,
    revision: u64,
    snapshots: std::cell::RefCell<BTreeMap<String, project::CachedSnapshot>>,
    #[cfg(test)]
    snapshot_builds: std::cell::Cell<usize>,
    output: W,
    documents: BTreeMap<String, Document>,
    published: BTreeSet<String>,
    shutdown: bool,
}

impl<W: Write> Server<W> {
    fn send(&mut self, body: &str) -> Result<(), String> {
        write!(self.output, "Content-Length: {}\r\n\r\n{body}", body.len())
            .map_err(|error| error.to_string())?;
        self.output.flush().map_err(|error| error.to_string())
    }

    fn respond<T: Serialize + ?Sized>(&mut self, id: &Value, result: &T) -> Result<(), String> {
        #[derive(Serialize)]
        struct Response<'a, T: ?Sized> {
            jsonrpc: &'static str,
            id: &'a Value,
            result: &'a T,
        }
        let response = Response {
            jsonrpc: "2.0",
            id,
            result,
        };
        self.send(&serde_json::to_string(&response).map_err(|error| error.to_string())?)
    }

    fn error(&mut self, id: &Value, code: i32, message: &str) -> Result<(), String> {
        #[derive(Serialize)]
        struct Error<'a> {
            code: i32,
            message: &'a str,
        }
        #[derive(Serialize)]
        struct Response<'a> {
            jsonrpc: &'static str,
            id: &'a Value,
            error: Error<'a>,
        }
        self.send(
            &serde_json::to_string(&Response {
                jsonrpc: "2.0",
                id,
                error: Error { code, message },
            })
            .map_err(|error| error.to_string())?,
        )
    }

    fn handle(&mut self, message: Value) -> Result<bool, String> {
        let method = message.member("method").and_then(Value::string);
        let id = message.member("id");
        match method {
            Some("initialize") => {
                let Some(id) = id else {
                    return Ok(false);
                };
                self.respond(id, &initialize_result())?;
            }
            Some("initialized") => {}
            Some("shutdown") => {
                self.shutdown = true;
                if let Some(id) = id {
                    self.respond(id, &())?;
                }
            }
            Some("exit") => return Ok(true),
            Some("textDocument/didOpen") => {
                if let Some(item) = message
                    .member("params")
                    .and_then(|value| value.member("textDocument"))
                    && let (Some(uri), Some(text)) = (
                        item.member("uri").and_then(Value::string),
                        item.member("text").and_then(Value::string),
                    )
                {
                    self.documents.insert(
                        uri.into(),
                        Document {
                            uri: uri.into(),
                            path: uri_to_path(uri)?,
                            text: text.into(),
                            parsed: Default::default(),
                        },
                    );
                    self.revision += 1;
                    self.publish_diagnostics()?;
                }
            }
            Some("textDocument/didChange") => {
                let params = message.member("params");
                let uri = params
                    .and_then(|value| value.member("textDocument"))
                    .and_then(|value| value.member("uri"))
                    .and_then(Value::string);
                let text = params
                    .and_then(|value| value.member("contentChanges"))
                    .and_then(Value::array)
                    .and_then(|changes| changes.last())
                    .and_then(|change| change.member("text"))
                    .and_then(Value::string);
                if let (Some(uri), Some(text)) = (uri, text)
                    && let Some(document) = self.documents.get_mut(uri)
                {
                    document.text = text.into();
                    document.parsed.take();
                    self.revision += 1;
                    self.publish_diagnostics()?;
                }
            }
            Some("textDocument/didSave") => {
                let params = message.member("params");
                let uri = params
                    .and_then(|value| value.member("textDocument"))
                    .and_then(|value| value.member("uri"))
                    .and_then(Value::string);
                let text = params
                    .and_then(|value| value.member("text"))
                    .and_then(Value::string);
                if let Some(uri) = uri {
                    if let (Some(document), Some(text)) = (self.documents.get_mut(uri), text) {
                        document.text = text.into();
                        document.parsed.take();
                    }
                    self.revision += 1;
                    self.publish_diagnostics()?;
                }
            }
            Some("textDocument/didClose") => {
                if let Some(uri) = document_uri(&message) {
                    self.documents.remove(uri);
                    self.revision += 1;
                    self.snapshots.borrow_mut().remove(uri);
                    self.publish_diagnostics()?;
                }
            }
            Some("textDocument/hover") => {
                if let Some(id) = id {
                    let result = self.hover(&message);
                    self.respond(id, &result)?;
                }
            }
            Some("textDocument/definition") => {
                if let Some(id) = id {
                    let result = self.definition(&message);
                    self.respond(id, &result)?;
                }
            }
            Some("textDocument/documentSymbol") => {
                if let Some(id) = id {
                    let result = self.document_symbols(&message).unwrap_or_default();
                    self.respond(id, &result)?;
                }
            }
            Some("textDocument/semanticTokens/full") => {
                if let Some(id) = id {
                    let result = self.semantic_tokens(&message);
                    self.respond(id, &result)?;
                }
            }
            Some("textDocument/formatting") => {
                if let Some(id) = id {
                    let result = self.formatting(&message);
                    self.respond(id, &result)?;
                }
            }
            Some("textDocument/codeAction") => {
                if let Some(id) = id {
                    let result = self.code_actions(&message);
                    self.respond(id, &result)?;
                }
            }
            Some(_) if id.is_some() => self.error(id.unwrap(), -32601, "method not found")?,
            Some(_) | None => {}
        }
        Ok(false)
    }
}

trait NumberValue {
    fn string_number(&self) -> Option<usize>;
}

impl NumberValue for Value {
    fn string_number(&self) -> Option<usize> {
        match self {
            Value::Number(value) => value.parse().ok(),
            _ => None,
        }
    }
}

struct TextIndex {
    byte_units: Vec<usize>,
    unit_bytes: Vec<usize>,
    byte_lines: Vec<usize>,
    code: Vec<bool>,
    line_starts: Vec<usize>,
    length: usize,
}
