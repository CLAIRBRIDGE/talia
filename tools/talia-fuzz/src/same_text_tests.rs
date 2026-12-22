use crate::same_text::{Place, split_places};

#[test]
fn a_place_is_taken_out_of_the_text_with_its_file_line_and_column() {
    let (text, places) = split_places("Talia main.tal:8:10: v is 4, outside 0..3");
    assert_eq!(text, "Talia <place>: v is 4, outside 0..3");
    assert_eq!(
        places,
        vec![Place {
            file: "main.tal".into(),
            line: 8,
            column: 10
        }]
    );
}

#[test]
fn a_place_inside_an_instance_keeps_its_whole_file_part() {
    let (text, places) = split_places("m1.tal[main.tal::c_a]:10:11: m1 has no state y");
    assert_eq!(text, "<place>: m1 has no state y");
    assert_eq!(places[0].file, "m1.tal[main.tal::c_a]");
    assert_eq!((places[0].line, places[0].column), (10, 11));
}

#[test]
fn a_text_with_no_place_stays_as_it_is() {
    let (text, places) = split_places("Z3 returned unknown: 3 of 4");
    assert_eq!(text, "Z3 returned unknown: 3 of 4");
    assert!(places.is_empty());
}
