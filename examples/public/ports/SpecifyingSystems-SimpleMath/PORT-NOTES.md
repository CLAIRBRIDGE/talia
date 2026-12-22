# SimpleMath port notes

- SimpleMath.tla has no variables, Init or Next. TLC only checks the eight ASSUME
  statements (distinct states: 0). Talia requires `state`, `init` and `step`, so
  `model.tal` declares `state placeholder: Bool` with `init { placeholder = True }`
  and `step { next {} }`. The model therefore has one state instead of zero. The
  assumptions are `assume` declarations, and the placeholder state does not change them.
- Constants a..g (cfg `a = a`, ...) are the enum `Value` (A..G).
- Upstream line `ASSUME {a, b} \in {{a, b}, c, {d, e}}` mixes model values and sets
  in one set, and Talia cannot type such a set. The port wraps each element in `type Item`
  (`Single(value)` or `Group(members)`), so membership keeps its meaning.
- The spec has no `expect` clauses, because upstream has no invariants or properties.
