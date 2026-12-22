//! The rows of the error forms (error_forms.rs): one run-time error of the
//! native engine each, as an Int expression with a hole for the failing value.

/// One run-time error of the native engine. `template` is an Int expression in
/// which `V` stands for the value; `good` makes it 1, `bad` makes it fail with
/// `text`. A `domain` row is a set: only the plain `choose` host takes it.
#[derive(Debug)]
pub struct Row {
    pub id: &'static str,
    pub text: &'static str,
    pub template: &'static str,
    pub bad: i64,
    pub good: i64,
    pub prelude: &'static str,
    /// The value may read a state. A `choose` over a set that reads a state
    /// is not an error when the set is empty: it disables the alternative.
    pub state: bool,
    pub domain: bool,
}

const fn row(
    id: &'static str,
    text: &'static str,
    template: &'static str,
    bad: i64,
    good: i64,
) -> Row {
    Row {
        id,
        text,
        template,
        bad,
        good,
        prelude: "",
        state: true,
        domain: false,
    }
}

const fn with(mut r: Row, prelude: &'static str) -> Row {
    r.prelude = prelude;
    r
}

const DOWN: &str = "fn down(n: Int) -> Int\n  requires n <= 3\n  decreases n\n{\n  if n <= 0 { 1 } else { down(n - 1) }\n}\n";
const DOWN_INNER: &str = "fn dn(n: Int) -> Int\n  requires n != 3\n  decreases n\n{\n  if n <= 0 { 1 } else { dn(n - 1) }\n}\n";
const FNEG: &str = "fn fneg(n: Int, k: Int) -> Int\n  decreases n\n{\n  if k == 0 { 1 } else { fneg(n - 1, k - 1) }\n}\n";
const GSAME: &str = "fn gsame(n: Int, k: Int) -> Int\n  decreases n\n{\n  if k == 0 { 1 } else { gsame(n, k - 1) }\n}\n";
const SHRINK: &str =
    "fn sh(n: Int, stop: Int) -> Int {\n  if n == stop { 1 } else { sh(n - 1, stop) }\n}\n";
const SLOT: &str = "type Slot { Slot(id: 0..1) }\n";

pub const ROWS: &[Row] = &[
    row(
        "div_zero",
        "division requires a positive divisor",
        "1 // V",
        0,
        1,
    ),
    row(
        "div_negative",
        "division requires a positive divisor",
        "1 // V",
        -1,
        1,
    ),
    row(
        "mod_zero",
        "modulo requires a positive divisor",
        "1 % V",
        0,
        2,
    ),
    row(
        "mod_negative",
        "modulo requires a positive divisor",
        "1 % V",
        -2,
        2,
    ),
    row("pow_zero_zero", "0 ^ 0 is undefined", "V ^ 0", 0, 1),
    row(
        "pow_negative",
        "power requires a non-negative exponent",
        "1 ^ V",
        -1,
        1,
    ),
    row(
        "overflow",
        "integer exceeds the native engine's 64-bit range",
        "V + 1 - 9223372036854775806",
        i64::MAX,
        i64::MAX - 1,
    ),
    with(
        row(
            "field_range",
            "id is outside its declared range",
            "Slot(id: V).id",
            5,
            1,
        ),
        SLOT,
    ),
    with(
        row(
            "field_range_copy",
            "id is outside its declared range",
            "Slot(..Slot(id: 0), id: V).id",
            5,
            1,
        ),
        SLOT,
    ),
    with(
        row(
            "fn_parameter_range",
            "b is outside its declared range",
            "bump(V)",
            5,
            1,
        ),
        "fn bump(b: 0..1) -> Int { b }\n",
    ),
    with(
        row(
            "fn_result_range",
            "cap return value is outside its declared range",
            "cap(V)",
            5,
            1,
        ),
        "fn cap(b: Int) -> 0..1 { b }\n",
    ),
    with(
        row(
            "requires_call",
            "call to 'half' violates requires",
            "half(V)",
            0,
            1,
        ),
        "fn half(n: Int) -> Int\n  requires n != 0\n{\n  n\n}\n",
    ),
    with(
        row(
            "recursive_requires_outer",
            "call to 'down' violates requires",
            "down(V)",
            5,
            2,
        ),
        DOWN,
    ),
    with(
        row(
            "recursive_requires_inner",
            "recursive call to 'dn' violates requires",
            "dn(V)",
            5,
            2,
        ),
        DOWN_INNER,
    ),
    with(
        row(
            "decreases_negative",
            "recursive call to 'fneg' has a negative decreases measure",
            "fneg(1, V)",
            2,
            1,
        ),
        FNEG,
    ),
    with(
        row(
            "decreases_not_smaller",
            "recursive call to 'gsame' does not decrease",
            "gsame(3, V)",
            1,
            0,
        ),
        GSAME,
    ),
    with(
        row(
            "structural_shrink",
            "recursive call to 'sh' does not structurally shrink parameter 'n'",
            "sh(1, V)",
            -1,
            0,
        ),
        SHRINK,
    ),
    row(
        "map_absent_key",
        "map lookup key is absent",
        "{0: 1}[V]",
        5,
        0,
    ),
    row("list_index", "list index is out of range", "[1][V]", 1, 0),
    row(
        "list_index_negative",
        "list index is out of range",
        "[1][V]",
        -1,
        0,
    ),
    row(
        "pick_empty",
        "pick has no element to choose (empty set)",
        "pick {i in 1..1 | i >= V}",
        2,
        1,
    ),
    row(
        "set_max_empty",
        "set.max requires a non-empty set",
        "set.max({i in 1..1 | i >= V})",
        2,
        1,
    ),
    row(
        "set_min_empty",
        "set.min requires a non-empty set",
        "set.min({i in 1..1 | i >= V})",
        2,
        1,
    ),
    row(
        "list_first_empty",
        "list.first requires a non-empty list",
        "list.first([i in [1] | i >= V])",
        2,
        1,
    ),
    row(
        "list_rest_empty",
        "list.rest requires a non-empty list",
        "list.length(list.rest([i in [1] | i >= V])) + 1",
        2,
        1,
    ),
    row(
        "list_max_empty",
        "list.max requires a non-empty list",
        "list.max([i in [1] | i >= V])",
        2,
        1,
    ),
    row(
        "list_min_empty",
        "list.min requires a non-empty list",
        "list.min([i in [1] | i >= V])",
        2,
        1,
    ),
    row(
        "list_remove_at",
        "list.remove_at index is out of range",
        "list.length(list.remove_at([1, 1], V))",
        5,
        0,
    ),
    row(
        "list_index_of_absent",
        "list.index_of element is absent",
        "list.index_of([0, V], 1)",
        2,
        1,
    ),
    row(
        "list_common_prefix_empty",
        "list.longest_common_prefix requires a non-empty set",
        "list.length(list.longest_common_prefix({l in {[1]} | list.length(l) >= V}))",
        2,
        1,
    ),
    row(
        "list_bounded_negative",
        "list.bounded length must be nonnegative",
        "set.size(list.bounded({1}, V))",
        -1,
        0,
    ),
    row(
        "sum_on_absent_key",
        "map lookup key is absent",
        "map.sum_on({0: 1}, {V})",
        5,
        0,
    ),
    Row {
        id: "choose_empty",
        text: "choose has no candidates (empty choice)",
        template: "{j in 1..1 | j >= V}",
        bad: 2,
        good: 1,
        prelude: "",
        state: false,
        domain: true,
    },
];
