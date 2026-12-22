# bosco port notes

Both models are fully ported. Deliberate differences in form:

- `APbosco.tla` (lines 1-27) only adds Apalache `@type` annotations and
  `INSTANCE bosco` with the same variables, so it is the same transition system as
  `bosco.tla`. Both are in `model.tal` as scenarios `ap_bosco` and `bosco`
  (both N=4, T=1, F=1, as in the two `.cfg` files). The compiler rejected a separate
  `bosco.tal` loaded by `use` (see below), so there is one file.
- `bosco.tla` lines 24-25 (`\div`): Talia has no `/` or `\div`. `moreNplus3Tdiv2`
  and `moreNminusTdiv2` are the largest `m` with `2 * m <= x + 2`, which equals
  `x \div 2 + 1`. The four ASSUMEs on lines 28-47 are kept as `assume`.
- Messages use an enum `Echo {Echo0, Echo1}` instead of the strings "ECHO0"/"ECHO1",
  and `pc` uses an enum `Pc`. The sets are isomorphic.
- `Init` line 192 (`pc \in [Corr -> {"V0","V1"}]`): Talia has no set of all functions,
  so `init` chooses the subset of processes that propose V1 (one initial state per
  function, the same initial states).
- `Receive` (lines 62-67) picks `r` from `SUBSET (P \times M)` with
  `r \subseteq sent \cup ...`. The port uses `set.subsets` of that bound set, which has the
  same members. `Step` distributes the existential over the disjunction, and the
  next-state relation is unchanged.
- `OneStep0` and `OneStep1` (lines 224-236) are defined upstream but neither `.cfg`
  checks them, so they are not ported.
- The `Pc` enum type of `pc` guarantees `TypeOK`'s `pc \in [Corr -> ...]`.

## A function over a module-declared enum, in a file loaded with `use`

A function that mentions a module-declared enum constructor checks when the module is loaded by `use` from another file:

```talia
# a.tal
type E {
  X
  Y
}
param n: Int
state s: E
fn c(r: E) -> Bool { r == X }
init { s = X }
step { next { s' = Y } }
invariant ok { c(s) || True }
scenario one { n = 2 }
# model.tal:  use a   (or use a *)
#             scenario two { a.n = 3 }
```

`talia check a.tal` and `talia check model.tal` both give no type error (`model.tal` as `use a *` plus `scenario two { a.n = 3 }` gives "2 states, 2 transitions" and the invariant holds).
