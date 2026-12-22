use std::{
    fs,
    io::{BufRead, BufReader, Read, Write},
    path::Path,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT_DIRECTORY: AtomicUsize = AtomicUsize::new(0);

struct Client {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Client {
    fn start() -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("lsp")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        Self {
            child,
            input,
            output,
        }
    }

    fn send(&mut self, body: &str) {
        write!(self.input, "Content-Length: {}\r\n\r\n{body}", body.len()).unwrap();
        self.input.flush().unwrap();
    }

    fn read(&mut self) -> String {
        let mut length = None;
        loop {
            let mut line = String::new();
            self.output.read_line(&mut line).unwrap();
            assert!(!line.is_empty(), "language server closed its output");
            if line == "\r\n" {
                break;
            }
            if let Some(value) = line.strip_prefix("Content-Length:") {
                length = Some(value.trim().parse::<usize>().unwrap());
            }
        }
        let mut body = vec![0; length.unwrap()];
        self.output.read_exact(&mut body).unwrap();
        String::from_utf8(body).unwrap()
    }

    fn request(&mut self, id: usize, method: &str, params: &str) -> String {
        self.send(&format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"{method}\",\"params\":{params}}}"
        ));
        loop {
            let response = self.read();
            if response.contains(&format!("\"id\":{id}")) {
                return response;
            }
        }
    }

    fn finish(mut self) {
        let response = self.request(99, "shutdown", "null");
        assert!(response.contains("\"id\":99"), "{response}");
        assert!(response.contains("\"result\":null"), "{response}");
        self.send("{\"jsonrpc\":\"2.0\",\"method\":\"exit\"}");
        drop(self.input);
        let output = self.child.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

fn temporary_directory() -> std::path::PathBuf {
    let sequence = NEXT_DIRECTORY.fetch_add(1, Ordering::Relaxed);
    let path =
        std::env::temp_dir().join(format!("talia-lsp-test-{}-{sequence}", std::process::id()));
    fs::create_dir(&path).unwrap();
    path
}

fn uri(path: &Path) -> String {
    format!("file://{}", path.display())
}

fn text_document(uri: &str, line: usize, character: usize) -> String {
    format!(
        "{{\"textDocument\":{{\"uri\":\"{uri}\"}},\"position\":{{\"line\":{line},\"character\":{character}}}}}"
    )
}

#[test]
fn snake_case_quick_fix_renames_declaration_and_qualified_project_uses() {
    let directory = temporary_directory();
    let model_path = directory.join("model.tal");
    let library_path = directory.join("lib.tal");
    let model = "use lib\nstate count: Int\ninit { count = lib.startValue }\nstep { next { count' = lib.addValue(count) } }\nspec main {}\n";
    let library = "pub const startValue = 0\npub fn addValue(currentValue: Int) -> Int { currentValue + 1 }\n";
    fs::write(&model_path, model).unwrap();
    fs::write(&library_path, library).unwrap();
    let model_uri = uri(&model_path);
    let library_uri = uri(&library_path);

    let mut client = Client::start();
    let initialized = client.request(1, "initialize", "{}");
    assert!(
        initialized.contains("\"codeActionProvider\":true"),
        "{initialized}"
    );
    client.send("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{model_uri}\",\"languageId\":\"talia\",\"version\":1,\"text\":{}}}}}}}",
        talia::artifact::quote(model)
    ));
    let diagnostics = [client.read(), client.read()];
    assert!(
        diagnostics
            .iter()
            .any(|message| message.contains("is not snake_case")),
        "{diagnostics:?}"
    );

    let action = client.request(
        2,
        "textDocument/codeAction",
        &format!(
            "{{\"textDocument\":{{\"uri\":\"{model_uri}\"}},\"range\":{{\"start\":{{\"line\":0,\"character\":0}},\"end\":{{\"line\":0,\"character\":0}}}},\"context\":{{\"diagnostics\":[]}}}}"
        ),
    );
    assert!(action.contains("\"kind\":\"quickfix\""), "{action}");
    assert!(action.contains(&model_uri), "{action}");
    assert!(action.contains(&library_uri), "{action}");
    assert!(action.contains("lib.start_value"), "{action}");
    assert!(
        action.contains("fn add_value(current_value: Int)"),
        "{action}"
    );

    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn language_server_reports_and_navigates_the_checked_model() {
    let directory = temporary_directory();
    let model_path = directory.join("model.tal");
    let companion_path = directory.join("model-spec.tal");
    let invalid = "# non-ASCII before every declaration: café 🚀\n\
type Mode {\n\
  Idle\n\
  Busy\n\
}\n\
state phase: Mode\n\
init { phase = Idle }\n\
step { next { phase' = Missing } }\n";
    let valid = invalid.replace("Missing", "Busy");
    let companion = "use model *\ninvariant valid { phase == Idle || phase == Busy }\n\
spec main {\n\
  expect Holds for valid\n\
}\n";
    fs::write(&model_path, invalid).unwrap();
    fs::write(&companion_path, companion).unwrap();
    let model_uri = uri(&model_path);
    let companion_uri = uri(&companion_path);

    let mut client = Client::start();
    let initialized = client.request(1, "initialize", "{}");
    assert!(initialized.contains("\"positionEncoding\":\"utf-16\""));
    assert!(initialized.contains("\"change\":1"));
    assert!(initialized.contains("\"hoverProvider\":true"));
    assert!(initialized.contains("\"definitionProvider\":true"));
    assert!(initialized.contains("\"documentSymbolProvider\":true"));
    client.send("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");

    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{model_uri}\",\"languageId\":\"talia\",\"version\":1,\"text\":{}}}}}}}",
        talia::artifact::quote(invalid)
    ));
    let diagnostic = client.read();
    assert!(diagnostic.contains("unknown name Missing"), "{diagnostic}");
    assert!(
        diagnostic.contains(
            "\"start\":{\"line\":7,\"character\":23},\"end\":{\"line\":7,\"character\":30}"
        ),
        "{diagnostic}"
    );

    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":\"{model_uri}\",\"version\":2}},\"contentChanges\":[{{\"text\":{}}}]}}}}",
        talia::artifact::quote(&valid)
    ));
    let model_diagnostics = client.read();
    assert!(
        model_diagnostics.contains("\"diagnostics\":[]"),
        "{model_diagnostics}"
    );

    let hover_state = client.request(2, "textDocument/hover", &text_document(&model_uri, 5, 8));
    assert!(hover_state.contains("state phase: Mode"), "{hover_state}");
    assert!(
        hover_state.contains(
            "\"start\":{\"line\":5,\"character\":6},\"end\":{\"line\":5,\"character\":11}"
        ),
        "{hover_state}"
    );

    let hover_constructor =
        client.request(3, "textDocument/hover", &text_document(&model_uri, 7, 23));
    assert!(
        hover_constructor.contains("constructor Busy: Mode"),
        "{hover_constructor}"
    );

    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{companion_uri}\",\"languageId\":\"talia\",\"version\":1,\"text\":{}}}}}}}",
        talia::artifact::quote(companion)
    ));
    let opened = [client.read(), client.read()];
    assert!(
        opened
            .iter()
            .all(|message| message.contains("\"diagnostics\":[]")),
        "{opened:?}"
    );
    let definition = client.request(
        4,
        "textDocument/definition",
        &text_document(&companion_uri, 1, 20),
    );
    assert!(definition.contains(&model_uri), "{definition}");
    assert!(
        definition.contains(
            "\"start\":{\"line\":5,\"character\":6},\"end\":{\"line\":5,\"character\":11}"
        ),
        "{definition}"
    );

    let symbols = client.request(
        5,
        "textDocument/documentSymbol",
        &format!("{{\"textDocument\":{{\"uri\":\"{model_uri}\"}}}}"),
    );
    for name in ["Mode", "phase", "init", "step"] {
        assert!(
            symbols.contains(&format!("\"name\":\"{name}\"")),
            "missing {name}: {symbols}"
        );
    }

    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn record_type_hover_includes_field_types() {
    let directory = temporary_directory();
    let path = directory.join("record.tal");
    let source = "type Reply {\n  Reply(process: Int, readable: Bool)\n}\nstate reply: Reply\ninit { reply = Reply(process: 1, readable: True) }\nstep { next {} }\ninvariant is_readable { reply.readable }\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = Client::start();
    client.request(1, "initialize", "{}");
    client.send("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{document_uri}\",\"languageId\":\"talia\",\"version\":1,\"text\":{}}}}}}}",
        talia::artifact::quote(source)
    ));
    let opened = client.read();
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");
    let hover = client.request(2, "textDocument/hover", &text_document(&document_uri, 0, 6));
    assert!(hover.contains("process: Int"), "{hover}");
    assert!(hover.contains("readable: Bool"), "{hover}");
    let field_hover = client.request(
        3,
        "textDocument/hover",
        &text_document(&document_uri, 6, 30),
    );
    assert!(
        field_hover.contains("field readable: Bool"),
        "{field_hover}"
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn derived_hover_definition_and_semantic_tokens_are_available() {
    let directory = temporary_directory();
    let path = directory.join("derived.tal");
    let source = "state count: Int\nderived doubled = count * 2\ninit { count = 0 }\nstep { next {} }\ninvariant safe { doubled >= count }\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");

    let (line, character) = locate(source, "doubled >= count", 0, 2);
    let hover = client.request(
        2,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(hover.contains("derived doubled = count * 2"), "{hover}");
    let definition = client.request(
        3,
        "textDocument/definition",
        &text_document(&document_uri, line, character),
    );
    assert!(
        definition.contains(
            "\"start\":{\"line\":1,\"character\":8},\"end\":{\"line\":1,\"character\":15}"
        ),
        "{definition}"
    );
    let tokens = client.request(
        4,
        "textDocument/semanticTokens/full",
        &format!("{{\"textDocument\":{{\"uri\":\"{document_uri}\"}}}}"),
    );
    assert!(tokens.contains("\"data\":["), "{tokens}");
    assert!(!tokens.contains("\"data\":[]"), "{tokens}");

    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn arithmetic_operator_hovers_and_hash_comment_tokens_are_available() {
    let directory = temporary_directory();
    let path = directory.join("operators.tal");
    let source = "const values: Set(Int) = {1, 2}\nconst remaining = values - {1}\nconst quotient = -7 // 2 # rounds down\nstate ready: Bool\ninit { ready = True }\nstep { next {} }\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");

    let (line, character) = locate(source, "//", 0, 0);
    let division = client.request(
        2,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(
        division.contains("rounds down: -7 // 2 is -4"),
        "{division}"
    );
    let (line, character) = locate(source, " - ", 0, 1);
    let subtraction = client.request(
        3,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(subtraction.contains("set difference"), "{subtraction}");
    let tokens = client.request(
        4,
        "textDocument/semanticTokens/full",
        &format!("{{\"textDocument\":{{\"uri\":\"{document_uri}\"}}}}"),
    );
    assert!(tokens.contains("\"data\":["), "{tokens}");
    assert!(!tokens.contains("\"data\":[]"), "{tokens}");

    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn spec_clause_names_support_hover_and_definition() {
    let directory = temporary_directory();
    let path = directory.join("clauses.tal");
    let source = "state count: Int\nderived bounded = count <= 2\nderived state_view = (count, count <= 2)\nderived next_count = count\ninit { count = 0 }\nstep { next {} }\ninvariant safe { bounded }\nspec main {\n  constraint bounded\n  action constraint next_count' <= 2\n  view state_view\n  check safe\n}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");

    for (id, needle, occurrence, expected) in [
        (2, "constraint bounded", 0, "derived bounded = count <= 2"),
        (3, "constraint next_count'", 0, "derived next_count = count"),
        (
            4,
            "view state_view",
            0,
            "derived state_view = (count, count <= 2)",
        ),
        (5, "check safe", 0, "invariant safe"),
    ] {
        let (line, character) = locate(source, needle, occurrence, needle.find(' ').unwrap() + 1);
        let hover = client.request(
            id,
            "textDocument/hover",
            &text_document(&document_uri, line, character),
        );
        assert!(hover.contains(expected), "{hover}");
        let definition = client.request(
            id + 10,
            "textDocument/definition",
            &text_document(&document_uri, line, character),
        );
        assert!(definition.contains(&document_uri), "{definition}");
    }

    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn tuple_type_hover_lists_each_position_type() {
    let directory = temporary_directory();
    let path = directory.join("tuple.tal");
    let source =
        "state pair: (Int, Bool)\ninit { pair = (1, True) }\nstep { next {} }\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = Client::start();
    client.request(1, "initialize", "{}");
    client.send("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{document_uri}\",\"languageId\":\"talia\",\"version\":1,\"text\":{}}}}}}}",
        talia::artifact::quote(source)
    ));
    let opened = client.read();
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");
    let hover = client.request(2, "textDocument/hover", &text_document(&document_uri, 0, 7));
    assert!(hover.contains("state pair: (Int, Bool)"), "{hover}");
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn action_hover_lists_edges_and_grouped_deltas() {
    let directory = temporary_directory();
    let path = directory.join("tool-structure.tal");
    let source = fs::read_to_string("tests/fixtures/tool-structure.tal").unwrap();
    fs::write(&path, &source).unwrap();
    let document_uri = uri(&path);
    let mut client = Client::start();
    client.request(1, "initialize", "{}");
    client.send("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{document_uri}\",\"languageId\":\"talia\",\"version\":1,\"text\":{}}}}}}}",
        talia::artifact::quote(&source)
    ));
    let opened = client.read();
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");
    let hover = client.request(
        2,
        "textDocument/hover",
        &text_document(&document_uri, 23, 8),
    );
    assert!(hover.contains("action timeout()"), "{hover}");
    assert!(hover.contains("[retries < max_retries]"), "{hover}");
    assert!(hover.contains("[else]"), "{hover}");
    assert!(hover.contains("phase' = Idle if pending' == 0"), "{hover}");
    assert!(hover.contains("via finish_round"), "{hover}");
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn enabled_operand_hover_shows_the_lowered_guard() {
    let directory = temporary_directory();
    let path = directory.join("enabled-hover.tal");
    let source = "state n: 0..1\ninit { n = 0 }\naction advance {\n  require n < 1\n  next { n' = n + 1 }\n}\nstep { advance }\ninvariant available { enabled advance <=> n < 1 }\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");
    let (line, character) = locate(source, "enabled advance", 0, "enabled ".len());
    let hover = client.request(
        2,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(hover.contains("action advance()"), "{hover}");
    assert!(hover.contains("enabled guard:"), "{hover}");
    assert!(
        hover.contains("G(advance) = n &lt; 1") || hover.contains("G(advance) = n < 1"),
        "{hover}"
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

fn locate(source: &str, needle: &str, occurrence: usize, shift: usize) -> (usize, usize) {
    let (offset, _) = source.match_indices(needle).nth(occurrence).unwrap();
    let line = source[..offset].matches('\n').count();
    let start = source[..offset].rfind('\n').map_or(0, |at| at + 1);
    (line, offset - start + shift)
}

fn open(client: &mut Client, uri: &str, source: &str) -> String {
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{uri}\",\"languageId\":\"talia\",\"version\":1,\"text\":{}}}}}}}",
        talia::artifact::quote(source)
    ));
    client.read()
}

fn initialized_client() -> Client {
    let mut client = Client::start();
    client.request(1, "initialize", "{}");
    client.send("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    client
}

#[test]
fn instantiated_module_types_hover_and_define_in_the_module() {
    let directory = temporary_directory();
    let model_path = directory.join("model.tal");
    let light_path = directory.join("light.tal");
    let model = "use light\n\
inst left = light()\n\
step { left.toggle }\n\
invariant valid { left.phase == left.Off }\n\
spec main { expect Holds for valid }\n";
    let light = "type Phase {\n  Off\n  On\n}\npub state phase: Phase\ninit { phase = Off }\npub action toggle { next { phase' = On } }\n";
    fs::write(&model_path, model).unwrap();
    fs::write(&light_path, light).unwrap();
    let model_uri = uri(&model_path);
    let light_uri = uri(&light_path);
    let mut client = initialized_client();
    let opened = [open(&mut client, &model_uri, model), client.read()];
    assert!(
        opened
            .iter()
            .all(|message| message.contains("\"diagnostics\":[]")),
        "{opened:?}"
    );

    let (line, character) = locate(model, "left.Off", 0, 6);
    let hover = client.request(
        2,
        "textDocument/hover",
        &text_document(&model_uri, line, character),
    );
    assert!(hover.contains("constructor Off: Phase"), "{hover}");
    let definition = client.request(
        3,
        "textDocument/definition",
        &text_document(&model_uri, line, character),
    );
    assert!(definition.contains(&light_uri), "{definition}");
    assert!(definition.contains("\"start\":{\"line\":1"), "{definition}");

    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn instance_members_calls_and_qualified_types_navigate_to_the_module() {
    let directory = temporary_directory();
    let model_path = directory.join("model.tal");
    let middle_path = directory.join("middle.tal");
    let library_path = directory.join("lib.tal");
    let model = "use lib\nuse middle\ninst c = lib(initial = lib.Red)\ninst fifo = middle()\nstate selected: lib.Color\ninit { selected = lib.Red }\nstep { next {} }\ninvariant access { c.nonneg && fifo.in_chan.value >= 0 && plus(c, 0) >= 0 }\nspec main {}\n";
    let middle = "use lib\npub state marker: Bool\ninst in_chan = lib(initial = lib.Red)\ninit { marker = True }\n";
    let library = "pub type Color {\n  Red\n  Blue\n}\nparam initial: Color\npub state value: Int\ninit { value = 0 }\npub fn plus(amount: Int) -> Int { value + amount }\npub invariant nonneg { value >= 0 }\n";
    fs::write(&model_path, model).unwrap();
    fs::write(&middle_path, middle).unwrap();
    fs::write(&library_path, library).unwrap();
    let model_uri = uri(&model_path);
    let library_uri = uri(&library_path);
    let mut client = initialized_client();
    let opened = open(&mut client, &model_uri, model);
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");

    for (needle, offset, hover_text) in [
        ("c.nonneg", 2, "invariant c.nonneg"),
        ("fifo.in_chan.value", 13, "state fifo.in_chan.value: Int"),
        ("plus(c, 0)", 1, "fn c.plus"),
        ("lib.Color", 5, "type Color"),
    ] {
        let (line, character) = locate(model, needle, 0, offset);
        let hover = client.request(
            2 + line,
            "textDocument/hover",
            &text_document(&model_uri, line, character),
        );
        assert!(hover.contains(hover_text), "{needle}: {hover}");
        let definition = client.request(
            20 + line,
            "textDocument/definition",
            &text_document(&model_uri, line, character),
        );
        assert!(definition.contains(&library_uri), "{needle}: {definition}");
    }

    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn parse_diagnostics_use_readable_messages_and_preserve_ranges() {
    let directory = temporary_directory();
    let path = directory.join("parse-error.tal");
    let source = "state count: Int\ninit { ! }\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(
        opened.contains("unexpected `!`, expected an expression or `choose`"),
        "{opened}"
    );
    assert!(
        opened.contains(
            "\"start\":{\"line\":1,\"character\":7},\"end\":{\"line\":1,\"character\":8}"
        ),
        "{opened}"
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn paxos_hover_and_definition_cover_state_field_constructor_and_fn() {
    let directory = temporary_directory();
    let path = directory.join("model.tal");
    let source = fs::read_to_string("tests/fixtures/paxos-view.tal").unwrap();
    fs::write(&path, &source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, &source);
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");

    let (line, character) = locate(&source, "state messages", 0, 8);
    let state = client.request(
        2,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(state.contains("state messages: Set(Message)"), "{state}");

    let (line, character) = locate(&source, "message.ballot", 0, 9);
    let field = client.request(
        3,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(field.contains("field ballot: "), "{field}");
    let local = client.request(
        4,
        "textDocument/hover",
        &text_document(&document_uri, line, character - 5),
    );
    assert!(local.contains("param message: Message"), "{local}");

    let (line, character) = locate(&source, "let ballot = message.ballot", 0, 6);
    let binding = client.request(
        5,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(binding.contains("let ballot: "), "{binding}");

    let (line, character) = locate(&source, ">= ballot &&", 0, 3);
    let reference = client.request(
        10,
        "textDocument/definition",
        &text_document(&document_uri, line, character),
    );
    let (let_line, let_character) = locate(&source, "let ballot = message", 0, 4);
    assert!(
        reference.contains(&format!(
            "\"start\":{{\"line\":{let_line},\"character\":{let_character}}}"
        )),
        "{reference}"
    );

    let (line, character) = locate(&source, "{Promise(", 0, 3);
    let constructor = client.request(
        6,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(
        constructor.contains("constructor Promise: Message"),
        "{constructor}"
    );
    let constructor_definition = client.request(
        7,
        "textDocument/definition",
        &text_document(&document_uri, line, character),
    );
    let (definition_line, definition_character) = locate(&source, "Promise(", 0, 0);
    assert!(
        constructor_definition.contains(&format!(
            "\"start\":{{\"line\":{definition_line},\"character\":{definition_character}}}"
        )),
        "{constructor_definition}"
    );

    let (line, character) = locate(&source, "chosen_at(ballot, value)", 0, 2);
    let function = client.request(
        8,
        "textDocument/hover",
        &text_document(&document_uri, line, character),
    );
    assert!(function.contains("fn chosen_at(ballot: "), "{function}");
    assert!(function.contains("Bool"), "{function}");
    let definition = client.request(
        9,
        "textDocument/definition",
        &text_document(&document_uri, line, character),
    );
    let (target_line, target_character) = locate(&source, "fn chosen_at", 0, 3);
    assert!(
        definition.contains(&format!(
            "\"start\":{{\"line\":{target_line},\"character\":{target_character}}}"
        )),
        "{definition}"
    );
    assert!(definition.contains(&document_uri), "{definition}");

    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn diagnostics_follow_open_save_and_carry_related_information() {
    let directory = temporary_directory();
    let path = directory.join("dup.tal");
    let source =
        "state phase: Int\nstate phase: Int\ninit { phase = 0 }\nstep { next {} }\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(opened.contains("duplicate declaration phase"), "{opened}");
    assert!(opened.contains("\"relatedInformation\""), "{opened}");
    assert!(opened.contains("phase first declared here"), "{opened}");
    assert!(
        opened.contains("\"range\":{\"start\":{\"line\":1,"),
        "{opened}"
    );
    assert!(
        opened.contains("\"location\":{\"uri\":\"")
            && opened.contains("\"start\":{\"line\":0,\"character\":6}"),
        "{opened}"
    );

    let fixed = source.replacen("state phase: Int\n", "", 1);
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didSave\",\"params\":{{\"textDocument\":{{\"uri\":\"{document_uri}\"}},\"text\":{}}}}}",
        talia::artifact::quote(&fixed)
    ));
    let saved = client.read();
    assert!(saved.contains("\"diagnostics\":[]"), "{saved}");
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn hover_and_definition_follow_imports_into_builtin_libraries() {
    let directory = temporary_directory();
    let path = directory.join("spec.tal");
    let source = "use talia:functions\nconst f = {0: 1}\nstate valid: Bool\ninit { valid = functions.is_injective(f) }\nstep { next {} }\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = [open(&mut client, &document_uri, source), client.read()];
    let opened = opened
        .into_iter()
        .find(|message| message.contains(&document_uri))
        .unwrap();
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");

    let hover = client.request(
        2,
        "textDocument/hover",
        &text_document(&document_uri, 3, 31),
    );
    assert!(hover.contains("fn is_injective"), "{hover}");
    let definition = client.request(
        3,
        "textDocument/definition",
        &text_document(&document_uri, 3, 31),
    );
    assert!(definition.contains("talia:functions"), "{definition}");
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn fair_domain_error_from_the_resolve_stage_shows_at_its_line() {
    let directory = temporary_directory();
    let path = directory.join("fair.tal");
    let source = "state choices: Set(Int)\nstate selected: Int\ninit {\n  choices  = set.of(1, 2)\n  selected = 1\n}\naction poke(d: Int) { next { selected' = d } }\nstep { choose d in choices { poke(d) } }\nspec main {\n  fair poke\n}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(opened.contains(&document_uri), "{opened}");
    assert!(
        opened.contains("cannot infer parameter domains for poke")
            && opened.contains("a relevant choose domain depends on current state"),
        "{opened}"
    );
    assert!(
        opened.contains("\"start\":{\"line\":9,\"character\":7}"),
        "{opened}"
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn resolve_error_in_an_imported_file_reaches_the_uri_of_that_file() {
    let directory = temporary_directory();
    let main = directory.join("main.tal");
    let library = directory.join("lib.tal");
    let main_source = "use lib *\n\nscenario s { n = 1 }\n\nspec main { run s }\n";
    let library_source = "param n: Int\n\npub state choices: Set(Int)\npub state selected: Int\n\ninit {\n  choices  = set.of(1, 2)\n  selected = n\n}\n\npub action poke(d: Int) { next { selected' = d } }\n\nstep { choose d in choices { poke(d) } }\n\nspec inner {\n  fair poke\n}\n";
    fs::write(&main, main_source).unwrap();
    fs::write(&library, library_source).unwrap();
    let (main_uri, library_uri) = (uri(&main), uri(&library));
    let mut client = initialized_client();
    let mut library_message = None;
    let mut main_message = None;
    let mut message = open(&mut client, &main_uri, main_source);
    loop {
        if message.contains(&format!("\"uri\":\"{library_uri}\"")) {
            library_message = Some(message.clone());
        } else if message.contains(&format!("\"uri\":\"{main_uri}\"")) {
            main_message = Some(message.clone());
        }
        if library_message.is_some() && main_message.is_some() {
            break;
        }
        message = client.read();
    }
    let library_message = library_message.unwrap();
    assert!(
        library_message.contains("cannot infer parameter domains for poke from")
            && library_message.contains("\"start\":{\"line\":15,\"character\":7}"),
        "{library_message}"
    );
    let main_message = main_message.unwrap();
    assert!(
        main_message.contains("\"diagnostics\":[]"),
        "{main_message}"
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn library_opened_by_itself_has_no_false_diagnostic() {
    let directory = temporary_directory();
    for (id, source) in [
        (
            0,
            "pub const value = 0\npub fn twice(x: Int) -> Int { x * 2 }\n",
        ),
        (
            1,
            "pub const value = 0\npub type Color {\n  Red\n  Blue\n}\n",
        ),
        (2, "state x: Int\npub action set { next { x' = 1 } }\n"),
    ] {
        let path = directory.join(format!("library{id}.tal"));
        fs::write(&path, source).unwrap();
        let mut client = initialized_client();
        let opened = open(&mut client, &uri(&path), source);
        assert!(opened.contains("\"diagnostics\":[]"), "{id}: {opened}");
        client.finish();
    }
    let path = directory.join("model.tal");
    let source = "state x: Int\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let mut client = initialized_client();
    let opened = open(&mut client, &uri(&path), source);
    assert!(
        opened.contains("the input bundle requires one init and one step"),
        "{opened}"
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn hover_and_definition_still_work_after_the_snapshot_resolves() {
    let directory = temporary_directory();
    let path = directory.join("valid.tal");
    let source = "state count: Int\ninit { count = 0 }\naction bump {\n  require count < 2\n  next { count' = count + 1 }\n}\nstep { bump }\nspec main {\n  allow Deadlock\n  fair bump\n}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");
    let (line, character) = locate(source, "fair bump", 0, 6);
    for id in [2, 3] {
        let hover = client.request(
            id,
            "textDocument/hover",
            &text_document(&document_uri, line, character),
        );
        assert!(hover.contains("action bump"), "{hover}");
    }
    let definition = client.request(
        4,
        "textDocument/definition",
        &text_document(&document_uri, line, character),
    );
    assert!(definition.contains(&document_uri), "{definition}");
    assert!(
        definition.contains("\"start\":{\"line\":2,"),
        "{definition}"
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

mod formatting;
mod symmetry_order;

fn token_types(response: &str) -> std::collections::BTreeMap<(usize, usize), u64> {
    let data = response
        .split_once("\"data\":[")
        .and_then(|(_, rest)| rest.split_once(']'))
        .unwrap()
        .0;
    let numbers = data
        .split(',')
        .filter(|part| !part.is_empty())
        .map(|part| part.trim().parse::<u64>().unwrap())
        .collect::<Vec<_>>();
    let mut types = std::collections::BTreeMap::new();
    let (mut line, mut column) = (0usize, 0usize);
    for token in numbers.chunks(5) {
        if token[0] > 0 {
            line += token[0] as usize;
            column = token[1] as usize;
        } else {
            column += token[1] as usize;
        }
        types.insert((line, column), token[3]);
    }
    types
}

#[test]
fn process_is_a_keyword_only_at_the_start_of_a_declaration() {
    let directory = temporary_directory();
    let path = directory.join("process.tal");
    let source = "const ids = 1..2\ntype Reply {\n  Reply(process: Int)\n}\nprocess node(ids) tracks pc: Pc start A {\n  A\n  B\n}\naction go(self: node[A -> B]) {}\naction serve(process: Int) { next {} }\nstep { node }\nspec main {}\n";
    fs::write(&path, source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, source);
    assert!(opened.contains("\"diagnostics\":[]"), "{opened}");
    let tokens = client.request(
        2,
        "textDocument/semanticTokens/full",
        &format!("{{\"textDocument\":{{\"uri\":\"{document_uri}\"}}}}"),
    );
    let types = token_types(&tokens);
    for (needle, occurrence, keyword) in [
        ("process node", 0, true),
        ("tracks", 0, true),
        ("start", 0, true),
        ("process: Int)\n}", 0, false),
        ("process: Int) {", 0, false),
    ] {
        let position = locate(source, needle, occurrence, 0);
        let kind = types.get(&position).copied();
        assert_eq!(kind == Some(0), keyword, "{needle}: {kind:?} in {tokens}");
    }
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}
