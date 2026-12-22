use std::{fs, path::Path};
use talia::format::{format_checked, format_source};

const FORMS: &str = "const ids = 1..2

process node(ids) tracks pc: Pc start A {
  A
  B
  C
  Crash
}

state count: Int

init { count = 0 }

action one(self: node[A -> B]) {
  next {
    count' = count + 1
  }
}

action split(self: node[B -> {A, C}]) { next { pc'[self] = if count > 1 { C } else { A } } }

action from_set(i: node[{A, B} -> C]) {}

action reset(i: node[_ -> A]) {}

action crash(i: node[_ - {Crash} -> Crash]) {}

action keep(self: node[C]) { next {} }

env action other(self: node[Crash -> Crash], peer: Int) {
  require peer in ids
  next {}
}

step {
  choose {
    node
    next {}
  }
}

spec main {}
";

#[test]
fn the_process_form_is_formatted_once() {
    let messy = FORMS.replace("    count' = count + 1", "    count'   =   count + 1");
    let formatted = format_checked("forms.tal", &messy).unwrap();
    assert_eq!(formatted, FORMS);
    assert_eq!(format_checked("forms.tal", &formatted).unwrap(), formatted);
    assert_eq!(format_source(FORMS).unwrap(), FORMS);
}

#[test]
fn the_process_fixtures_are_formatted() {
    let mut files = Vec::new();
    for (port, file) in super::ports::copies() {
        files.push(
            Path::new("tests/fixtures/process-ports")
                .join(port)
                .join(file),
        );
    }
    for entry in fs::read_dir("tests/fixtures/process").unwrap() {
        files.push(entry.unwrap().path());
    }
    let dump = crate::support::test_folder("process-format");
    let mut unformatted = Vec::new();
    for path in files {
        let source = fs::read_to_string(&path).unwrap();
        let formatted =
            format_source(&source).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        assert_eq!(
            format_source(&formatted).unwrap(),
            formatted,
            "{}",
            path.display()
        );
        if formatted != source {
            let name = path.display().to_string().replace('/', "__");
            fs::create_dir_all(&dump).unwrap();
            fs::write(dump.join(name), &formatted).unwrap();
            unformatted.push(path.display().to_string());
        }
    }
    assert!(unformatted.is_empty(), "{unformatted:?}");
}
