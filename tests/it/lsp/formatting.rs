use super::*;

const LIBRARY: &str = "pub const value = 0\nderived short=value+1\nderived longer_name=value*2\n";

fn formatting(client: &mut Client, id: usize, uri: &str) -> Option<Vec<serde_json::Value>> {
    let response = client.request(
        id,
        "textDocument/formatting",
        &format!(
            "{{\"textDocument\":{{\"uri\":\"{uri}\"}},\"options\":{{\"tabSize\":8,\"insertSpaces\":false}}}}"
        ),
    );
    let response: serde_json::Value = serde_json::from_str(&response).unwrap();
    assert!(response.get("error").is_none(), "{response}");
    response["result"].as_array().cloned()
}

fn edit_text(edits: &[serde_json::Value]) -> &str {
    assert_eq!(edits.len(), 1, "{edits:?}");
    edits[0]["newText"].as_str().unwrap()
}

#[test]
fn formatting_is_advertised_and_range_formatting_is_not() {
    let mut client = Client::start();
    let response = client.request(1, "initialize", "{}");
    assert!(
        response.contains("\"documentFormattingProvider\":true"),
        "{response}"
    );
    assert!(
        !response.contains("documentRangeFormattingProvider"),
        "{response}"
    );
    client.finish();
}

#[test]
fn formatting_gives_the_text_of_talia_fmt_for_three_shapes() {
    let directory = temporary_directory();
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/formatter");
    let sources = [
        include_str!("../../fixtures/formatter/block-indentation.before").to_string(),
        fs::read_to_string(fixtures.join("wrapped-positions.before")).unwrap(),
        "derived short=count+1\nderived longer_name=count*2\n".to_string(),
    ];
    let mut client = initialized_client();
    for (at, source) in sources.iter().enumerate() {
        let path = directory.join(format!("shape{at}.tal"));
        fs::write(&path, source).unwrap();
        let document_uri = uri(&path);
        open(&mut client, &document_uri, source);
        let expected = talia::format::format_checked(&path.display().to_string(), source).unwrap();
        assert_ne!(&expected, source, "fixture {at} must need formatting");
        let edits = formatting(&mut client, 10 + at, &document_uri).unwrap();
        assert_eq!(edit_text(&edits), expected, "fixture {at}");
        let range = &edits[0]["range"];
        assert_eq!(range["start"]["line"], 0);
        assert_eq!(range["start"]["character"], 0);
        assert_eq!(range["end"]["line"], source.matches('\n').count());
        assert_eq!(range["end"]["character"], 0);
    }
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_formatted_document_gets_no_edit() {
    let directory = temporary_directory();
    let path = directory.join("done.tal");
    let formatted = talia::format::format_checked("done.tal", LIBRARY).unwrap();
    fs::write(&path, &formatted).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    open(&mut client, &document_uri, &formatted);
    assert_eq!(formatting(&mut client, 2, &document_uri), Some(Vec::new()));
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn the_unsaved_buffer_wins_over_the_file_on_disk() {
    let directory = temporary_directory();
    let path = directory.join("buffer.tal");
    let formatted = talia::format::format_checked("buffer.tal", LIBRARY).unwrap();
    assert_ne!(formatted, LIBRARY);
    fs::write(&path, LIBRARY).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    open(&mut client, &document_uri, &formatted);
    assert_eq!(formatting(&mut client, 2, &document_uri), Some(Vec::new()));
    fs::write(&path, &formatted).unwrap();
    client.send(&format!(
        "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":\"{document_uri}\",\"version\":2}},\"contentChanges\":[{{\"text\":{}}}]}}}}",
        talia::artifact::quote(LIBRARY)
    ));
    client.read();
    let edits = formatting(&mut client, 3, &document_uri).unwrap();
    assert_eq!(edit_text(&edits), formatted);
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_document_with_a_parse_error_gets_no_edit_and_no_error() {
    let directory = temporary_directory();
    let path = directory.join("broken.tal");
    let broken = "pub const  value=\nderived short=(value+1\n";
    fs::write(&path, broken).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, broken);
    assert!(opened.contains("\"severity\":1"), "{opened}");
    assert_eq!(formatting(&mut client, 2, &document_uri), None);
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_module_file_that_is_not_the_entry_is_formatted() {
    let directory = temporary_directory();
    let entry = directory.join("main.tal");
    let library = directory.join("lib.tal");
    fs::write(&library, LIBRARY).unwrap();
    let main =
        "use lib\nstate total: Int\ninit { total = 0 }\nstep { total' = lib.value + total }\n";
    fs::write(&entry, main).unwrap();
    let mut client = initialized_client();
    open(&mut client, &uri(&entry), main);
    let library_uri = uri(&library);
    open(&mut client, &library_uri, LIBRARY);
    let edits = formatting(&mut client, 2, &library_uri).unwrap();
    assert_eq!(
        edit_text(&edits),
        talia::format::format_checked("lib.tal", LIBRARY).unwrap()
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}
