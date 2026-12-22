use std::{collections::BTreeMap, fs, path::Path};
use talia::{backend, check, modules};

const COPIES: &str = "tests/fixtures/process-ports";
const PORTS: &str = "examples/public/ports";

pub fn copies() -> Vec<(String, String)> {
    let mut copies = Vec::new();
    for port in fs::read_dir(COPIES).unwrap() {
        let port = port.unwrap().path();
        for file in fs::read_dir(&port).unwrap() {
            let file = file.unwrap().path();
            if file.extension().is_some_and(|extension| extension == "tal") {
                copies.push((
                    port.file_name().unwrap().to_string_lossy().into_owned(),
                    file.file_name().unwrap().to_string_lossy().into_owned(),
                ));
            }
        }
    }
    copies.sort();
    copies
}

pub fn checked(port: &str, file: &str, replacement: Option<&str>) -> check::Checked {
    let folder = Path::new(PORTS).join(port);
    let mut files = BTreeMap::new();
    for entry in fs::read_dir(&folder).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "tal") {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            files.insert(name, fs::read_to_string(&path).unwrap());
        }
    }
    if let Some(text) = replacement {
        files.insert(file.to_string(), text.to_string());
    }
    let provider = modules::FileMapProvider::new(files).unwrap();
    let project =
        modules::load(&provider, file).unwrap_or_else(|error| panic!("{port}/{file}: {error}"));
    check::check_with_names(project.declarations, project.names)
        .unwrap_or_else(|error| panic!("{port}/{file}: {error}"))
}

fn tla(port: &str, file: &str, replacement: Option<&str>) -> String {
    let checked = checked(port, file, replacement);
    backend::compile(&checked, "Model")
        .unwrap_or_else(|error| panic!("{port}/{file}: {error}"))
        .artifacts
        .source
}

fn without_locations(text: &str) -> String {
    let mut output = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(".tal:") {
        let (head, tail) = rest.split_at(at + ".tal:".len());
        let digits = |value: &str| value.chars().take_while(char::is_ascii_digit).count();
        let line = digits(tail);
        let column = if line > 0 && tail[line..].starts_with(':') {
            digits(&tail[line + 1..])
        } else {
            0
        };
        if line == 0 || column == 0 {
            output.push_str(head);
            rest = tail;
            continue;
        }
        let start = head[..at]
            .rfind(|character: char| !(character.is_alphanumeric() || "_-./".contains(character)))
            .map_or(0, |position| position + 1);
        output.push_str(&head[..start]);
        output.push_str("<source>");
        rest = &tail[line + 1 + column..];
    }
    output.push_str(rest);
    output
}

fn generated_prefix(word: &str) -> Option<&str> {
    let numbered = |prefix: &str, rest: &str| {
        !rest.is_empty()
            && rest
                .chars()
                .all(|character| character.is_ascii_digit() || character == '_')
            && rest.starts_with(|character: char| character.is_ascii_digit())
            && !prefix.is_empty()
    };
    let split = word.find(|character: char| character.is_ascii_digit())?;
    let (prefix, rest) = word.split_at(split);
    let generated = prefix == "local_generated_"
        || prefix == "input_"
        || (prefix.starts_with("Talia")
            && prefix.ends_with('_')
            && prefix[5..prefix.len() - 1].chars().all(char::is_alphabetic));
    (generated && numbered(prefix, rest)).then_some(prefix)
}

fn rename_generated(text: &str, mut rename: impl FnMut(&str, &str) -> String) -> String {
    let mut output = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(start) =
        rest.find(|character: char| character.is_alphanumeric() || character == '_')
    {
        output.push_str(&rest[..start]);
        let tail = &rest[start..];
        let end = tail
            .find(|character: char| !(character.is_alphanumeric() || character == '_'))
            .unwrap_or(tail.len());
        let word = &tail[..end];
        match generated_prefix(word) {
            Some(prefix) => output.push_str(&rename(prefix, word)),
            None => output.push_str(word),
        }
        rest = &tail[end..];
    }
    output.push_str(rest);
    output
}

fn flat_blocks(text: &str) -> Vec<String> {
    text.split("\n\n")
        .map(|block| block.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

fn canonical(mut blocks: Vec<String>) -> String {
    let header = blocks.remove(0);
    let key = |block: &String| rename_generated(block, |prefix, _| format!("{prefix}#"));
    blocks.sort_by_cached_key(key);
    let sorted = std::iter::once(header)
        .chain(blocks)
        .collect::<Vec<_>>()
        .join("\n\n");
    let mut numbers = BTreeMap::<String, usize>::new();
    let mut counts = BTreeMap::<String, usize>::new();
    rename_generated(&sorted, |prefix, word| {
        let next = counts.entry(prefix.to_string()).or_default();
        let value = *numbers.entry(word.to_string()).or_insert_with(|| {
            *next += 1;
            *next
        });
        format!("{prefix}{value}")
    })
}

pub fn normalized(text: &str) -> String {
    canonical(flat_blocks(&without_locations(text)))
}

pub fn difference(original: &str, copy: &str) -> String {
    let left = original.lines().collect::<Vec<_>>();
    let right = copy.lines().collect::<Vec<_>>();
    let first = left
        .iter()
        .zip(&right)
        .position(|(left, right)| left != right)
        .unwrap_or(left.len().min(right.len()));
    let from = first.saturating_sub(3);
    let show = |lines: &[&str]| {
        lines[from.min(lines.len())..(first + 12).min(lines.len())]
            .iter()
            .map(|line| format!("    {line}"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    format!(
        "line {}:\n  original:\n{}\n  copy:\n{}",
        first + 1,
        show(&left),
        show(&right)
    )
}

#[test]
fn each_process_copy_emits_the_tla_of_its_port() {
    let copies = copies();
    assert!(!copies.is_empty());
    let mut failures = Vec::new();
    for (port, file) in &copies {
        let copy = fs::read_to_string(Path::new(COPIES).join(port).join(file)).unwrap();
        let original = normalized(&tla(port, file, None));
        let converted = normalized(&tla(port, file, Some(&copy)));
        if original != converted {
            let dump = crate::support::test_folder("process-ports");
            fs::create_dir_all(&dump).unwrap();
            fs::write(dump.join(format!("{port}-{file}.original.tla")), &original).unwrap();
            fs::write(dump.join(format!("{port}-{file}.copy.tla")), &converted).unwrap();
            failures.push(format!(
                "{port}/{file}: {}",
                difference(&original, &converted)
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

#[test]
fn the_comparison_sees_a_changed_target() {
    let port = "DiningPhilosophers";
    let file = "dining_philosophers_pcal.tal";
    let copy = fs::read_to_string(Path::new(COPIES).join(port).join(file)).unwrap();
    let changed = copy.replace("philosopher[Eat -> Loop]", "philosopher[Eat -> Think]");
    assert_ne!(copy, changed);
    assert_ne!(
        normalized(&tla(port, file, Some(&copy))),
        normalized(&tla(port, file, Some(&changed)))
    );
}
