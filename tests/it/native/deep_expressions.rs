use std::{
    fs,
    io::{BufRead, BufReader, Read, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
    sync::{
        Mutex,
        atomic::{AtomicU64, Ordering},
    },
    time::Instant,
};

const CHAIN_TERMS: usize = 100_000;
const SUITE_CHAIN_TERMS: usize = 5_000;
const NESTING_DEPTH: usize = 5_000;
const GRAPH_NODES: usize = 200;

static TEMPORARY_SERIAL: AtomicU64 = AtomicU64::new(0);
static LIVE_ENGINE_LOCK: Mutex<()> = Mutex::new(());

struct TemporaryDirectory(PathBuf);

impl TemporaryDirectory {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "talia-deep-expressions-{}-{}",
            std::process::id(),
            TEMPORARY_SERIAL.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, source).unwrap();
        path
    }
}

impl Drop for TemporaryDirectory {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

fn model(property: &str, expression: &str) -> String {
    format!(
        "state value: Int\ninit {{ value = 0 }}\nstep {{ next {{}} }}\ninvariant {property} {{ {expression} }}\nspec main {{}}\n"
    )
}

fn conjunction_source(terms: usize) -> String {
    let mut expression = String::with_capacity(terms * 24);
    for index in 0..terms {
        if index != 0 {
            expression.push_str(" &&\n  ");
        }
        expression.push_str(&format!("value >= -{index}"));
    }
    model("large_conjunction", &expression)
}

fn sum_source(terms: usize) -> String {
    assert_eq!(terms % 2, 0);
    let mut expression = String::with_capacity(terms * 10 + 8);
    for index in 0..terms {
        if index != 0 {
            expression.push_str(" + ");
        }
        expression.push_str(if index % 2 == 0 { "value" } else { "-value" });
    }
    expression.push_str(" == 0");
    model("large_sum", &expression)
}

fn nested_source(depth: usize) -> String {
    let mut expression = String::with_capacity(depth * 2 + 10);
    expression.extend(std::iter::repeat_n('(', depth));
    expression.push_str("value >= 0");
    expression.extend(std::iter::repeat_n(')', depth));
    model("deep_nesting", &expression)
}

fn graph_source(nodes: usize) -> String {
    let names = (0..nodes)
        .map(|index| format!("N{index}"))
        .collect::<Vec<_>>();
    let node_set = names.join(", ");
    let directed_path = names
        .windows(2)
        .map(|edge| format!("({}, {})", edge[0], edge[1]))
        .collect::<Vec<_>>()
        .join(", ");
    let directed_cycle = format!("{directed_path}, ({}, {})", names[nodes - 1], names[0]);
    let undirected_path = names
        .windows(2)
        .map(|edge| format!("{{{}, {}}}", edge[0], edge[1]))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "use talia:graphs\n\ntype Node {{\n  {}\n}}\n\nconst nodes = {{{node_set}}}\nconst directed_path = {{{directed_path}}}\nconst directed_cycle = {{{directed_cycle}}}\nconst undirected_path = {{{undirected_path}}}\n\nstate correct: Bool\ninit {{\n  correct =\n    graphs.reachable(directed_path, {{{}}}) == nodes &&\n    graphs.reachable(directed_cycle, {{{}}}) == nodes &&\n    graphs.is_connected(nodes, undirected_path)\n}}\nstep {{ next {{}} }}\ninvariant graph_200 {{ correct }}\nspec main {{}}\n",
        names.join("\n  "),
        names[0],
        names[0],
    )
}

fn command_failure(label: &str, command: &mut Command) -> Option<String> {
    let started = Instant::now();
    let output = command.output().unwrap();
    let elapsed = started.elapsed();
    eprintln!("TIMING {label}: {:.3}s", elapsed.as_secs_f64());
    (!output.status.success()).then(|| {
        format!(
            "{label} exited {:?}\nstdout:\n{}\nstderr:\n{}",
            output.status.code(),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn assert_command(label: &str, command: &mut Command) {
    if let Some(failure) = command_failure(label, command) {
        panic!("{failure}");
    }
}

struct LspClient {
    child: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl LspClient {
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
        let expected = format!("\"id\":{id}");
        loop {
            let message = self.read();
            if message.contains(&expected) {
                return message;
            }
        }
    }

    fn finish(mut self) {
        let response = self.request(99, "shutdown", "null");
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

fn uri(path: &Path) -> String {
    format!("file://{}", path.display())
}

#[test]
fn formatter_compiler_and_lsp_handle_long_and_deep_expressions() {
    formatter_compiler_and_lsp_handle(SUITE_CHAIN_TERMS);
}

#[test]
#[ignore = "slow"]
fn formatter_compiler_and_lsp_handle_large_and_deep_expressions() {
    formatter_compiler_and_lsp_handle(CHAIN_TERMS);
}

fn formatter_compiler_and_lsp_handle(chain_terms: usize) {
    let nesting_depth = NESTING_DEPTH;
    let temporary = TemporaryDirectory::new();
    let conjunction = conjunction_source(chain_terms);
    let nesting = nested_source(nesting_depth);
    let conjunction_path = temporary.write("conjunction.tal", &conjunction);
    let nesting_path = temporary.write("nesting.tal", &nesting);

    assert_command(
        &format!("fmt {chain_terms}-term conjunction"),
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("fmt")
            .arg(&conjunction_path)
            .arg("--write"),
    );
    assert_command(
        &format!("fmt {nesting_depth}-deep nesting"),
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("fmt")
            .arg(&nesting_path)
            .arg("--write"),
    );
    assert_command(
        &format!("compile {chain_terms}-term conjunction"),
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("compile")
            .arg(&conjunction_path)
            .arg("--out")
            .arg(temporary.0.join("conjunction-build")),
    );
    assert_command(
        &format!("compile {nesting_depth}-deep nesting"),
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("compile")
            .arg(&nesting_path)
            .arg("--out")
            .arg(temporary.0.join("nesting-build")),
    );

    let started = Instant::now();
    let mut lsp = LspClient::start();
    let initialized = lsp.request(1, "initialize", "{}");
    assert!(
        initialized.contains("\"textDocumentSync\""),
        "{initialized}"
    );
    lsp.send("{\"jsonrpc\":\"2.0\",\"method\":\"initialized\",\"params\":{}}");
    for (path, source) in [(&conjunction_path, &conjunction), (&nesting_path, &nesting)] {
        lsp.send(&format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{}\",\"languageId\":\"talia\",\"version\":1,\"text\":{}}}}}}}",
            uri(path),
            talia::artifact::quote(source)
        ));
        let diagnostics = lsp.read();
        assert!(diagnostics.contains("\"diagnostics\":[]"), "{diagnostics}");
    }
    lsp.finish();
    eprintln!(
        "TIMING LSP {chain_terms}-term conjunction and {nesting_depth}-deep nesting: {:.3}s",
        started.elapsed().as_secs_f64()
    );
}

fn live_engine_handles_large_deep_and_graph_models(engine: &str) {
    live_engine_handles_cases(engine, &["conjunction", "sum", "nesting", "graph"]);
}

fn live_engine_handles_cases(engine: &str, wanted: &[&str]) {
    let _serial = LIVE_ENGINE_LOCK
        .lock()
        .unwrap_or_else(|error| error.into_inner());
    let temporary = TemporaryDirectory::new();
    let mut cases = vec![
        (
            "conjunction",
            temporary.write("conjunction.tal", &conjunction_source(CHAIN_TERMS)),
            "large_conjunction",
        ),
        (
            "sum",
            temporary.write("sum.tal", &sum_source(CHAIN_TERMS)),
            "large_sum",
        ),
        (
            "nesting",
            temporary.write("nesting.tal", &nested_source(NESTING_DEPTH)),
            "deep_nesting",
        ),
        (
            "graph",
            temporary.write("graph.tal", &graph_source(GRAPH_NODES)),
            "graph_200",
        ),
    ];
    cases.retain(|(case, _, _)| wanted.contains(case));
    if engine == "apalache" {
        cases.retain(|(case, _, _)| !matches!(*case, "conjunction" | "graph"));
    }
    if let Ok(selected) = std::env::var("TALIA_DEEP_CASE") {
        cases.retain(|(case, _, _)| *case == selected);
    }
    let timeout = std::env::var("TALIA_DEEP_TIMEOUT").unwrap_or_else(|_| "900".into());
    let mut failures = Vec::new();
    for (case, path, property) in &cases {
        if let Some(failure) = command_failure(
            &format!("{engine} {case}"),
            Command::new(env!("CARGO_BIN_EXE_talia"))
                .arg("check")
                .arg(path)
                .arg("--engine")
                .arg(engine)
                .arg("--property")
                .arg(property)
                .arg("--length")
                .arg("1")
                .arg("--timeout")
                .arg(&timeout),
        ) {
            failures.push(failure);
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn native_handles_deep_nesting_and_graph_models() {
    live_engine_handles_cases("native", &["nesting", "graph"]);
}

#[test]
#[ignore = "slow: the 100,000-term conjunction takes about 5 minutes on a debug build"]
fn native_handles_large_deep_and_graph_models() {
    live_engine_handles_large_deep_and_graph_models("native");
}

mod tool_apalache;
mod tool_tlc;
mod tool_z3;
