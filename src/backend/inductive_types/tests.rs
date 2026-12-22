use crate::{check, parser};

fn checked(source: &str) -> check::Checked {
    check::check(parser::parse("strings.tal", source).unwrap()).unwrap()
}

#[test]
fn the_literals_are_each_string_of_the_arena_and_of_each_scenario() {
    let model = crate::backend::resolve::resolve(&checked(
        "type Tag {\n  Tag(label: String)\n}\n\
         param names: Set(String)\nparam tag: Tag\nconst spare = \"const\"\n\
         fn named(n: String) -> Bool { n == \"fn\" }\n\
         state name: String\n\
         init { name = \"init\" }\n\
         action rename {\n  require name == \"guard\" || named(name) || name == spare\n  \
         next { name' = tag.label }\n}\n\
         step { choose {\n  rename\n} }\n\
         invariant known { name != \"invariant\" && !set.contains(names, name) }\n\
         scenario one {\n  names = set.of(\"nested\", \"set\")\n  tag = Tag(label: \"record\")\n}\n\
         scenario two {\n  names = set.of(\"two\")\n  tag = Tag(label: \"other\")\n}\n\
         spec main {\n  run one, two\n}\n",
    ))
    .unwrap();
    assert_eq!(
        model.string_literals.iter().collect::<Vec<_>>(),
        [
            "const",
            "fn",
            "guard",
            "init",
            "invariant",
            "nested",
            "other",
            "record",
            "set",
            "two"
        ]
    );
}

#[test]
fn the_inductive_module_checks_each_string_against_the_literals() {
    let checked = checked(
        "type Tag {\n  Tag(label: String, level: 0..1)\n}\n\
         state name: String\nstate names: Set(String)\nstate table: Map(String, String)\n\
         state tag: Tag\nstate slot: Option(String)\nstate count: 0..1\n\
         init {\n  name = \"a\"\n  names = {}\n  table = {:}\n  tag = Tag(label: \"a\", level: 0)\n  \
         slot = None\n  count = 0\n}\n\
         action bump {\n  require name == \"b\" && count == 0\n  next { count' = 1 }\n}\n\
         step { bump }\n\
         invariant small { count == 0 }\n\
         spec main {\n  allow Deadlock\n}\n",
    );
    let compilation = crate::backend::compile_apalache_inductive(&checked, "Model").unwrap();
    let source = &compilation.artifacts.source;
    let definition = |name: &str| {
        let start = source
            .find(&format!("\n{name} =="))
            .unwrap_or_else(|| panic!("no {name}:\n{source}"));
        let body = &source[start + 1..];
        body[..body.find("\n\n").unwrap_or(body.len())].to_string()
    };
    let literals = "{\"a\", \"b\"}";
    let start = definition(crate::artifact::INDUCTIVE_TYPES);
    let type_ok = definition("TaliaTypeOK");
    assert!(start.matches(literals).count() >= 6, "{start}");
    assert!(type_ok.matches(literals).count() >= 6, "{type_ok}");
    assert!(type_ok.contains("VariantGetUnsafe"), "{type_ok}");

    let bounded = crate::backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(
        !bounded.artifacts.source.contains(literals),
        "{}",
        bounded.artifacts.source
    );
}
