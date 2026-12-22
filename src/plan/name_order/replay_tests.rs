use super::classes::{Fixed, reserved_words, start_names};
use super::*;

fn printed(probe: &str) -> String {
    std::fs::read_to_string(format!(
        "{}/tests/fixtures/name_order/tlc-1.7.4/{probe}.printed",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap()
}

fn strings(text: &str) -> Vec<String> {
    let mut names = vec![];
    let mut characters = text.chars();
    while let Some(character) = characters.next() {
        if character != '"' {
            continue;
        }
        let mut name = String::new();
        while let Some(character) = characters.next() {
            match character {
                '"' => break,
                '\\' => name.push(characters.next().unwrap()),
                _ => name.push(character),
            }
        }
        names.push(name);
    }
    names
}

fn class(name: &str) -> Class {
    classify(name, &BTreeMap::new())
}

#[test]
fn the_start_table_is_what_tlc_printed_before_the_first_token_of_the_module() {
    let names = strings(&printed("PB6S"));
    let root = names.iter().position(|name| name == "PB6S").unwrap();
    assert_eq!(names[..root], start_names().collect::<Vec<_>>()[..]);
    for name in &names[root + 1..] {
        if name != "zz" {
            assert!(matches!(class(name), Class::Fixed(_)), "{name}");
        }
    }
}

#[test]
fn each_reserved_word_has_its_measured_result_and_is_a_keyword() {
    for (word, result) in reserved_words() {
        let output = printed(&format!("PB5F_{word}"));
        let measured = if output.contains("error: ") {
            "stops"
        } else if strings(&output).first().map(String::as_str) == Some("aa") {
            "forced"
        } else {
            "fixed"
        };
        assert_eq!(result, measured, "{word}: {output}");
        assert!(matches!(class(word), Class::Fixed(_)), "{word}");
    }
}

#[test]
fn a_number_token_above_the_32_bit_range_stops_tlc_so_it_is_an_ordinary_string() {
    for probe in ["PB6N1", "PB6N2"] {
        assert!(
            printed(probe).contains("can't handle a number this big"),
            "{probe}"
        );
    }
    assert_eq!(strings(&printed("PB6N3")), ["zz", "2147483647", "aa"]);
    assert_eq!(strings(&printed("PB6N4")), ["zz", "aa", "4294967296"]);
    assert_eq!(class("2147483647"), Class::Numeral);
    assert_eq!(class("2147483648"), Class::Literal);
    assert_eq!(class("4294967296"), Class::Literal);
}

#[test]
fn a_string_outside_ascii_is_a_literal_that_keeps_its_place() {
    assert_eq!(strings(&printed("PB4J")), ["?t?", "abc"]);
    for name in ["é", "été", "«»", "é->"] {
        assert_eq!(class(name), Class::Literal, "{name}");
    }
    assert_eq!(class("->"), Class::Fixed(Fixed::Symbol));
}

#[test]
fn names_rank_where_the_first_definition_writes_them() {
    let output = printed("PB1");
    let picked = |label: &str| {
        output
            .lines()
            .map(strings)
            .find(|line| line.first().map(String::as_str) == Some(label))
            .and_then(|line| line.get(1).cloned())
            .unwrap()
    };
    assert_eq!(picked("B1"), "zq");
    assert_eq!(picked("B2"), "x");
    assert_eq!(picked("B3"), "PrintT");
    assert_eq!(picked("B6"), "7");
    assert_eq!(picked("B8"), "z w");
    for name in [
        "zq", "x", "PrintT", "fb", "aq", "zz", "aa", "zp", "a", "Init", "fa",
    ] {
        assert_eq!(class(name), Class::Field, "{name}");
    }
    assert_eq!(class("7"), Class::Numeral);
    assert_eq!(class("TLC"), Class::Fixed(Fixed::Module));
    assert_eq!(class("BOOLEAN"), Class::Fixed(Fixed::Start));
    for name in ["z w", "a b"] {
        assert_eq!(class(name), Class::Literal, "{name}");
    }
    let expected = ["aa", "z w", "", "a-b", "a\"b", "007"];
    assert_eq!(strings(&printed("PB4I")), expected);
    assert_eq!(class("aa"), Class::Field);
    for name in &expected[1..] {
        assert_eq!(class(name), Class::Literal, "{name:?}");
    }
    assert!(printed("PB4B_WF_x").contains("error: "));
    assert_eq!(class("WF_x"), Class::Literal);
    assert_eq!(class("WF_"), Class::Fixed(Fixed::Keyword));
    assert_eq!(strings(&printed("PB2")), ["C1", "1a"]);
    assert_eq!(class("1a"), Class::Field);
}

#[test]
fn the_configuration_and_the_header_place_names_before_the_definition() {
    let output = strings(&printed("PB4D"));
    assert_eq!(output[..4], ["M", "s1", "s2", "tq"]);
    assert_eq!(output.last().map(String::as_str), Some("3"));
    assert_eq!(
        strings(&printed("PB4H")),
        ["PB4H", "EXTENDS", "Integers", "FiniteSets", "aa"]
    );
    for name in ["Integers", "FiniteSets", "TLC", "Model"] {
        assert_eq!(class(name), Class::Fixed(Fixed::Module), "{name}");
    }
    assert_eq!(strings(&printed("PB4G1")), ["v_x", "aa"]);
    assert_eq!(strings(&printed("PB4G2")), ["aa", "v_x"]);
    assert_eq!(strings(&printed("PB4E")), ["b c", "a b"]);
    assert_eq!(strings(&printed("PB4F")), ["a b", "b c"]);
}
