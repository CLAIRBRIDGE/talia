use super::*;

const SOURCE: &str = "
type Tag {
  Tag(items: Set(Int), n: Int)
}
type Box {
  Full(items: Set(Int))
  Empty
}
state sets: Map(Set(Int), Int)
state lists: Map(List(Int), Int)
state maps: Map(Map(Int, Int), Int)
state recs: Map(Tag, Int)
state tups: Map((Set(Int), Int), Int)
state opts: Map(Option(Set(Int)), Int)
state boxes: Map(Box, Int)
init {
  sets = {:}
  lists = {:}
  maps = {:}
  recs = {:}
  tups = {:}
  opts = {:}
  boxes = {:}
}
step { next {} }
";

fn stores(sort: &str, default: &str, entries: &[(&str, &str)]) -> String {
    entries.iter().fold(
        format!("((as const {sort}) {default})"),
        |array, (key, value)| format!("(store {array} {key} {value})"),
    )
}

fn key_text(ty: &ValueType, flip: bool, model: &core::Model) -> String {
    let order = |entries: [(&'static str, &'static str); 2]| {
        if flip {
            [entries[1], entries[0]]
        } else {
            entries
        }
    };
    match ty {
        ValueType::Int => "1".into(),
        ValueType::Set(_) => stores(
            "(Array Int Bool)",
            "false",
            &order([("1", "true"), ("2", "true")]),
        ),
        ValueType::List(element) => format!(
            "({} {} 2)",
            list_constructor(element),
            stores("(Array Int Int)", "0", &order([("0", "1"), ("1", "2")]))
        ),
        ValueType::Map(key, value) => format!(
            "({} {} {} 2)",
            map_constructor(key, value),
            stores("(Array Int Int)", "0", &order([("0", "1"), ("1", "2")])),
            stores(
                "(Array Int Bool)",
                "false",
                &order([("0", "true"), ("1", "true")])
            )
        ),
        ValueType::Tuple(elements) => format!(
            "({} {})",
            tuple_constructor(ty),
            elements
                .iter()
                .map(|element| key_text(element, flip, model))
                .collect::<Vec<_>>()
                .join(" ")
        ),
        ValueType::Record(owner) => {
            let (constructor, fields) = model.records[owner]
                .constructors
                .iter()
                .find(|(_, fields)| !fields.is_empty())
                .expect("a constructor with a field");
            format!(
                "({} {})",
                record_constructor(*owner, constructor),
                fields
                    .iter()
                    .map(|(_, ty)| key_text(ty, flip, model))
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        }
        _ => unreachable!("key type of the test model: {ty:?}"),
    }
}

#[test]
fn a_key_that_holds_an_array_reads_its_own_value() {
    let (_, compilation) = super::super::tests::compile(SOURCE);
    let model = &compilation.source;
    assert_eq!(model.states.len(), 7);
    for state in &model.states {
        let symbol = model.symbol(*state);
        let ty = symbol.ty.as_ref().unwrap();
        let ValueType::Map(key, value) = ty else {
            unreachable!()
        };
        let key_sort = sort(key).unwrap();
        let text = format!(
            "({} {} {} 1)",
            map_constructor(key, value),
            stores(
                &format!("(Array {key_sort} Int)"),
                "0",
                &[(&key_text(key, true, model), "2")]
            ),
            stores(
                &format!("(Array {key_sort} Bool)"),
                "false",
                &[(&key_text(key, false, model), "true")]
            ),
        );
        let decoded = decode_value(&text, ty, model, 4).unwrap();
        let trace::Value::Map(entries) = &decoded else {
            panic!("{}: {decoded:?}", symbol.source_name)
        };
        assert_eq!(entries.len(), 1, "{}: {decoded:?}", symbol.source_name);
        assert_eq!(
            entries[0].1,
            trace::Value::Int("2".into()),
            "{}: {decoded:?}",
            symbol.source_name
        );
    }
}
