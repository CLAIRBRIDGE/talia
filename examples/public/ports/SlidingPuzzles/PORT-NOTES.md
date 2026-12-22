# SlidingPuzzles port notes

## TypeOK

Upstream `SlidingPuzzles.tla` has the line `TypeOK == board \in SUBSET Piece`, where
`Piece == SUBSET Pos`. `SUBSET SUBSET Pos` has 2^(2^20) elements, so it cannot be
materialized as a set. The port states the same condition as
`all pc in board { pc subseteq pos }`, which is equivalent for a set-valued
`board` and is what TLC evaluates by membership. `state board` is typed
`Set(Set((Int, Int)))`.

## ChooseOne and move

`ChooseOne(S, P(_))` is inlined as `piece_at(s)`, a `pick` with the same
predicate (`P(x) /\ \A y \in S : P(y) => y = x`). `update` is named
`update_boards` because `update` is a Talia keyword. `dir` and `move` keep
their names. `Next` is the action `slide`, with `\E e \in empty` as
`choose e in empty` and `board' \in update(e, empty)` as a second `choose`.

## SlidingPuzzles_anim

`SlidingPuzzles_anim.tla` (EXTENDS TLC, SVG, SequencesExt, SlidingPuzzles) only
defines SVG drawing operators, `AnimAlias` (`ALIAS AnimAlias`) and `AnimWatch`.
These are display tooling and do not change states or checked properties, so
`sliding_puzzles_anim.tal` only loads the base module. The `.cfg` is the
scenario `sliding_puzzles_anim` with the same invariants.
