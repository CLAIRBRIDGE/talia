# braf port notes

Entry: `model.tal` (BufferedRandomAccessFile.cfg, scenario `small`). `random_access_file.tal` is
module RandomAccessFile, the abstract spec of `refines raf`. Module Common is spread over both
files and `braf_types.tal` (the constants as params, the array operators as zero-based lists,
`write_to_file` and `truncate_or_extend_file` as functions). The three modules are all in
`specifications/braf/BufferedRandomAccessFile.tla` (lines 3, 298, 383).

## Deliberate differences

1. The enum `Symbol` is in `braf_types.tal`, because both files use it. Upstream gets Symbols and
   ArbitrarySymbol from module Common (lines 383-420).
2. `Inv2CanAlwaysBeRestored` (line 233) is four properties, its conjuncts:
   `flush_buffer_possible_when_dirty`, `flush_buffer_makes_progress`,
   `seek_curr_possible_when_not_dirty`, `seek_curr_restores_inv2`.
3. `Array(T, len)` and `ArrayOfAnyLength(T)` are lists. `\E len \in 1..MaxOffset: \E data \in
   Array(SymbolOrArbitrary, len)` is `data in data_arrays` (all lists of length 1..MaxOffset),
   and the data length is `data.size`.
4. The port of `ArraySlice(buff, 0, Min(BuffSz, length - lo))` (line 52) clamps the end at 0
   (`relevant_content`), because `SubSeq` with an end before its start is empty, while a Talia slice end
   below 0 counts from the end.
5. TLA+ `\div` in Seek (line 130) is `pos - pos % buff_sz`. `pos` is non-negative.
6. `FillBuffer` and `Seek` are one action `seek`. `SetLength`'s `file_pointer' \in Offset` is
   `choose pointer in pointers`.
7. Properties of a step are step invariants over action predicates (`seek(offset) =>
   raf.seek(offset)`). The checker does not check `[][A => B]_vars` on stuttering steps, where it holds.
8. TypeOK, Inv1, Inv3, Inv4 and Inv5 are `derived` values (`type_ok`, ...) with an `invariant`
   named `type_ok_holds`, ... over each. Inv2 is the derived `inv2`, a precondition, not an
   invariant (the cfg comments it out, line 6 of the cfg).
9. The ASSUMEs on constants are `assume` in both files. BuffSz > 0 is `buff_sz_is_positive`.

## Not covered

- `ALIAS Alias`: it only changes the trace display.
