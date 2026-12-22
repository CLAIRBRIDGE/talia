use super::*;

#[test]
fn an_order_read_under_symmetric_shows_at_its_line() {
    let directory = temporary_directory();
    let path = directory.join("order.tal");
    let source = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/symmetry/order-max-temporal.tal"),
    )
    .unwrap();
    fs::write(&path, &source).unwrap();
    let document_uri = uri(&path);
    let mut client = initialized_client();
    let opened = open(&mut client, &document_uri, &source);
    assert!(opened.contains("set.max reads the order"), "{opened}");
    let line = source
        .lines()
        .position(|line| line.contains("set.max"))
        .unwrap();
    assert!(
        opened.contains(&format!("\"range\":{{\"start\":{{\"line\":{line},")),
        "{opened}"
    );
    client.finish();
    fs::remove_dir_all(directory).unwrap();
}
