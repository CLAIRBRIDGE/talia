use super::*;

pub fn run() -> Result<bool, String> {
    let input = io::stdin();
    let output = io::stdout();
    let mut reader = BufReader::new(input.lock());
    let mut server = Server {
        load_cache: Default::default(),
        revision: 0,
        snapshots: Default::default(),
        #[cfg(test)]
        snapshot_builds: Default::default(),
        output: BufWriter::new(output.lock()),
        documents: BTreeMap::new(),
        published: BTreeSet::new(),
        shutdown: false,
    };
    while let Some(message) = read_message(&mut reader)? {
        if server.handle(message)? {
            return Ok(server.shutdown);
        }
    }
    Ok(server.shutdown)
}

pub(super) fn read_message(reader: &mut impl BufRead) -> Result<Option<Value>, String> {
    let mut content_length = None;
    loop {
        let mut line = String::new();
        let read = reader
            .read_line(&mut line)
            .map_err(|error| error.to_string())?;
        if read == 0 {
            if content_length.is_none() {
                return Ok(None);
            }
            return Err("unexpected EOF in LSP headers".into());
        }
        if line == "\r\n" || line == "\n" {
            break;
        }
        let Some((name, value)) = line.split_once(':') else {
            return Err("invalid LSP header".into());
        };
        if name.eq_ignore_ascii_case("Content-Length") {
            content_length = Some(
                value
                    .trim()
                    .parse::<usize>()
                    .map_err(|_| "invalid Content-Length")?,
            );
        }
    }
    let length = content_length.ok_or("missing Content-Length")?;
    let mut body = vec![0; length];
    reader
        .read_exact(&mut body)
        .map_err(|error| error.to_string())?;
    let body = std::str::from_utf8(&body).map_err(|_| "LSP message is not UTF-8")?;
    Value::parse(body).map(Some)
}

pub(super) fn initialize_result() -> serde_json::Value {
    serde_json::json!({
        "capabilities": {
            "positionEncoding": "utf-16",
            "textDocumentSync": {
                "openClose": true,
                "change": 1,
                "save": { "includeText": true }
            },
            "hoverProvider": true,
            "definitionProvider": true,
            "documentSymbolProvider": true,
            "codeActionProvider": true,
            "documentFormattingProvider": true,
            "semanticTokensProvider": {
                "legend": {
                    "tokenTypes": [
                        "keyword", "namespace", "type", "enumMember", "parameter",
                        "variable", "property", "function", "number", "string", "comment"
                    ],
                    "tokenModifiers": []
                },
                "full": true
            }
        },
        "serverInfo": { "name": "talia", "version": env!("CARGO_PKG_VERSION") }
    })
}

pub(super) fn document_uri(message: &Value) -> Option<&str> {
    message
        .member("params")?
        .member("textDocument")?
        .member("uri")?
        .string()
}

pub(super) fn request_position(message: &Value) -> Option<(&str, usize, usize)> {
    let params = message.member("params")?;
    let uri = params.member("textDocument")?.member("uri")?.string()?;
    let position = params.member("position")?;
    let line = position.member("line")?.string_number()?;
    let character = position.member("character")?.string_number()?;
    Some((uri, line, character))
}

pub(super) fn uri_to_path(uri: &str) -> Result<PathBuf, String> {
    let encoded = uri
        .strip_prefix("file://")
        .ok_or("Talia LSP supports file:// documents")?;
    let bytes = encoded.as_bytes();
    let mut decoded = Vec::with_capacity(bytes.len());
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] == b'%' {
            let digits = bytes
                .get(at + 1..at + 3)
                .ok_or("short percent escape in file URI")?;
            let text = std::str::from_utf8(digits).map_err(|_| "invalid file URI escape")?;
            decoded.push(u8::from_str_radix(text, 16).map_err(|_| "invalid file URI escape")?);
            at += 3;
        } else {
            decoded.push(bytes[at]);
            at += 1;
        }
    }
    let path = String::from_utf8(decoded).map_err(|_| "file URI path is not UTF-8")?;
    Ok(PathBuf::from(path))
}

pub(super) fn path_to_uri(path: &Path) -> String {
    let mut uri = String::from("file://");
    for byte in path.to_string_lossy().bytes() {
        if byte.is_ascii_alphanumeric() || matches!(byte, b'/' | b'-' | b'_' | b'.' | b'~') {
            uri.push(byte as char);
        } else {
            uri.push_str(&format!("%{byte:02X}"));
        }
    }
    uri
}
