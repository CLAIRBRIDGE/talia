use super::*;

const LIMIT: usize = 1000;

fn deep(shape: &str, depth: usize) -> String {
    let expression = match shape {
        "paren" => format!("{}0{}", "(".repeat(depth), ")".repeat(depth)),
        "if" => format!(
            "{}0{}",
            "IF TRUE THEN ".repeat(depth),
            " ELSE 0".repeat(depth)
        ),
        "let" => (0..depth)
            .map(|i| format!("LET a{i} == 0 IN "))
            .chain(["0".to_string()])
            .collect(),
        _ => unreachable!("{shape}"),
    };
    format!(
        "---- MODULE Deep ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = {expression}\nNext == x' = x\nInv == x \\in Nat\n====\n"
    )
}

fn import(shape: &str, depth: usize) -> (Output, PathBuf, PathBuf) {
    let folder = new_folder(&format!("nesting-{shape}-{depth}"));
    std::fs::create_dir_all(&folder).unwrap();
    let tla = folder.join("Deep.tla");
    std::fs::write(&tla, deep(shape, depth)).unwrap();
    std::fs::write(
        folder.join("Deep.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let out = folder.join("out");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    (output, tla, folder)
}

#[test]
fn an_expression_deeper_than_the_limit_is_refused_at_its_place() {
    for shape in ["paren", "if", "let"] {
        let (output, tla, folder) = import(shape, LIMIT + 1);
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let _ = std::fs::remove_dir_all(&folder);
        assert_eq!(output.status.code(), Some(2), "{shape}: {stderr}");
        let message = format!(": TLA+ syntax: the expression nests deeper than {LIMIT} levels");
        let line = format!("{}:4:", tla.display());
        assert!(
            stderr.contains(&line) && stderr.contains(&message),
            "{shape}: expected {line}COLUMN{message} in {stderr}"
        );
        if shape == "paren" {
            let column = "Init == x = ".len() + LIMIT + 2;
            let place = format!("{line}{column}{message}");
            assert!(stderr.contains(&place), "expected {place} in {stderr}");
        }
    }
}

#[test]
fn an_expression_at_the_limit_is_imported() {
    let (output, _, folder) = import("paren", LIMIT);
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let _ = std::fs::remove_dir_all(&folder);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
}
