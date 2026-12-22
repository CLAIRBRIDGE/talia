# The parent table on disk (`src/explore/columns.rs`: `ParentTable`, `FixedColumn`)

`parent_table.tal` (new). Run: `talia check tests/self/spill/parent_table.tal --exact`. 29 checks, 1,884 states in
the main scenario (up to 23,988 for a mutant).

The Disk form (a file of rows, a buffer, a cut) shows the same table as the Memory form (a vector): `same_length`,
`same_get`, `same_rows`. A cut never grows (`cut_never_grows`), a push after a cut is refused and appends nothing
(`refused_after_cut`), and a push that gave Ok is visible (`push_visible_ok`). `rows()` reads runs of 2 (4,096 in the
code) through `get_rows` and gives a prefix of the table that it started with, the whole table when it ends without an
error (`iterator_is_a_prefix`, `iterator_whole_or_error`); a direct `get_rows` gives the rows of the range and no more
(`range_matches_table`). A caller holds the table by a shared borrow while it iterates, so no push, flush or truncate
runs inside one iteration; the model keeps that rule.
Caught mutants: 1 `truncate` without the min against the length (`same_length`); 2 `len` ignores the cut (`same_length`);
3 a push after a cut is not refused (`push_visible_ok`); 4 `get` ignores the cut (`same_get`); 5 `get_rows` counts from
the physical length (`range_matches_table`); 6 `get_rows` forgets `first` in the file part (`iterator_is_a_prefix`,
`range_matches_table`).
Not modeled: the 8-byte row format, the direct-I/O blocks (the open block is "the buffer"), file system errors, the
metadata charge. Tests only: `src/explore/columns_tests.rs`. The failure of a parent-column append stopping the search
is `m_parent_append_ignored` in `spill.tal`.
