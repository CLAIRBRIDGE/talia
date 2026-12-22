use super::*;

#[test]
fn a_record_of_a_sum_by_tag_needs_its_tag_proven() {
    assert_refused(
        "SumTagLie",
        "SumTagLie.tla:10:13",
        "this record has the tag \"Wr\" of Wr in the field op, but not the fields of Wr",
    );
    assert_refused(
        "SumTagSet",
        "SumTagSet.tla:9:15",
        "a record set whose field op holds several tags (\"Rd\", \"Wr\")",
    );
    assert_refused(
        "SumTagBinder",
        "SumTagBinder.tla:9:49",
        "the tag of this record is not proven: it meets the declared type Req by tag op",
    );
    assert_refused(
        "SumTagCompare",
        "SumTagCompare.tla:11:12",
        "this record has the tag \"Wr\" of Wr in the field op, but not the fields of Wr",
    );
    assert_refused(
        "SumKindOtherSet",
        "SumKindOtherSet.tla:9:13",
        "one value has two kinds: a model value and a value of the declared type W",
    );
}
