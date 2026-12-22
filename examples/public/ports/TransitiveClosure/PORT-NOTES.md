# TransitiveClosure port notes

- The upstream module has no variables, Init or Next. The whole check is its two
  ASSUME statements (the `ASSUME` lines after `TC4` and `TC5`), ported as `assume`
  declarations. Talia requires state, an `init` and a `step`, so the port adds
  `state placeholder: 0..0` with an idle action. This yields 1 state where the
  manifest says 0.
- `TC(R)` (upstream definition using `Seq(S)`, infinite) is not ported, because TLC cannot
  evaluate it and nothing uses it.
- `TC5(R(_,_), S, s, t)` keeps its operator parameter as a function-typed parameter.
  `CR[n \in Nat, v \in S]` is the recursive `tc5_cr` with `requires n >= 0`.
- `TC2`'s `C[n]` is `tc2_step`; `TC3` uses `decreases` over the missing pairs of
  `support(r) x support(r)`; `TC4`'s local `TCR` is `tc4_rec` with `R` and `S`
  passed explicitly.
- `TC1`'s `BoundedSeq(S, n)` is `list.bounded(s, n)`. Sequences are zero-based.
