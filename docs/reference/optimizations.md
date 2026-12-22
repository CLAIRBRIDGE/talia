# Known optimizations in generated output

Talia generates TLA+ for TLC and Apalache and SMT-LIB for Z3. The tables below show how the
compiler rewrites source expressions to reduce work for each backend. Only the generated text
changes. Each property must keep its verdict and the distinct-state count must stay the same.

TLC and native must still produce valid counterexamples of the same shortest length. If several
traces tie, the engine can return a different one. Z3 may also find a different valid
counterexample, which the native engine replays to confirm it. The
[switch rules](check-options.md#switch-rules) describe which differences to expect.

If a rewrite slows down your model, look up its `--disable-opt` name. If you suspect a wrong
result, compare `--engine native` with `--engine tlc` and report the discrepancy.

## TLA+ for TLC

The Switch column gives the [name to pass to `--disable-opt`](check-options.md#optimization-names).
Even with a blank cell, `tla-simplify` and `tla-range-proof` can affect the generated text.

| Source form | Generated form | Why | Switch |
| --- | --- | --- | --- |
| `list.permutations(S)` | TLC's `Permutations` over the indices of one enumeration of `S` | The rewrite avoids nested recursive folds that TLC previously evaluated millions of times. | |
| A set image with two or more independent binders | One flat comprehension `{e : x \in A, y \in B}`, guarded for empty domains | This form has no nested `UNION` with repeated membership scans. | |
| `set.min(S)`, `set.max(S)` | `CHOOSE` over Talia's total value order | This form has no recursive accumulator. The extremum is unique. | |
| Independent mapped update fragments | Factored form `(A1 \/ A2) /\ (B1 \/ B2)` | This form has no expansion into one disjunct per combination. | |
| Repeated CRDT intermediate maps and reductions | Lazy `LET` bindings for repeated values and for reductions that do not depend on the binder ([details](#details-of-the-longer-rows)) | Intermediate maps and minima are shared. | |
| Repeated graph queries and recursive call arguments | The emitter writes lazy `LET` bindings that the call arguments and the contract checks share | Each sub-DAG input is computed once, and the `requires` and `decreases` checks still run. | |
| Point map insertion/replacement | `(key :> value) @@ source`, or `[source EXCEPT ![key] = value]` for a checked replacement in a fixed map ([details](#details-of-the-longer-rows)) | TLC does not rebuild every map cell with a conditional. | |
| Repeated lookup source | The emitter writes one lazy source that `DOMAIN` and the indexing both use | A computed source is not repeated in a guarded lookup. | |
| Shared expressions instantiated under one resolver substitution | Internal DAG sharing ([details](#details-of-the-longer-rows)) | Lowering keeps the sharing of the DAG and does not expand each incoming edge. | |
| Indexed writes with an unequal literal key after a total literal prefix | No overlap assertion for that pair ([details](#details-of-the-longer-rows)) | A comparison of literals inside TLC's integer range proves that the keys are disjoint, and the errors of earlier keys are not dropped. | |
| `set.to_list(S)` | The emitter appends the elements in one enumeration, then calls TLC `SortSeq` with the existing total order | The text has no nested list folds and does not rebuild the accumulator again and again. TLC 1.7.4 still sorts by insertion. | |
| Enum and tuple/record ordering | The emitter writes linear enum-rank expressions and nested lexicographic comparisons of the suffixes | No comparison clause copies a growing equal prefix. | |
| Repeated inferred fairness families with identical domains and alpha-equivalent arguments | The first family only ([details](#details-of-the-longer-rows)) | The redundant fairness relation checks are gone. | |
| Legacy chained map insertions and indexed updates | The emitter writes a fresh lazy `LET` binding for the previous map, and `DOMAIN` and the lookup share it | The emitted intermediate maps grow in step with the number of updates. The insertion of an absent key and the overlap guards stay. | |
| An enum value | A model value: one `CONSTANT` of the module, set in each `.cfg` | TLC fingerprints a model value by its short name, and a string by each character. | |
| A call whose arguments are only state names, constants and parameters | The function's body, with each parameter replaced by its argument, except in three cases ([details](#details-of-the-longer-rows)) | This form needs no lazy value and context for each argument. | `tla-inline-args` |
| A type check written as a predicate ([forms](#details-of-the-longer-rows)) | One `\in` of a record set, a function set or a union, or one `\subseteq` | TLC tests these sets in Java, with no enumeration. | `tla-membership` |
| `list.lex_leq(a, b)` | A `CHOOSE` of the first position that differs, then one comparison of the lengths or of the elements at that position | This form has no recursion. The scan stops at that position. | |
| `list.index_of(set.to_list(s), wanted)` of a total constant set | One zero-argument table for the whole search | A fold runs again at each call, because TLC does not cache a recursive `LET`. | |
| `if any x in s { p } { pick {x in s \| p} }` | The `CHOOSE` with no test of its own | The first test already found an element. The two tests are the same evaluation, so no error is skipped. | |
| `pick {x in s \| p}` with a predicate `p` that cannot fail | One `LET` of the filtered set, then a test and a `CHOOSE` on that name | The test and the choice read one filter. A predicate that can fail keeps its source form, so no error moves. | |
| A closed expression in the main module: it reads no state variable and no bound name | One zero-argument definition. A value of only literals stays in place, and a record set, a function set and a union stay lazy | TLC evaluates the definition once, at start. A failure stays at the same first use. | `tla-constant-hoist` |
| A value repeated under a quantifier that depends on its variable | One lazy `LET` at the start of the quantifier's body | The value cannot move to the top of the definition. | `tla-let-share` |
| A value under a quantifier that does not read its variable or a name bound below it | One lazy `LET` above the quantifier, except below a prime or `ENABLED` | TLC evaluates the value once, not once for each element. | `tla-let-share` |
| A call argument that can fail and that the body may not read, of a type with no set and no map | `IF ({c} # {}) THEN call ELSE call` ([details](#details-of-the-longer-rows)) | TLA+ passes an argument by name, so TLC can skip it where native and Z3 evaluate it. This test evaluates `c` one time. | |
| Any rule above that moves a string or a field name | A `TaliaNameOrder` definition at the start of the module ([details](#details-of-the-longer-rows)) | TLC compares strings and fields by the order in which it first read each name. This order takes part in the result of `CHOOSE` and `pick`, so it must not change. | |

### Details of the longer rows

Repeated CRDT intermediate maps and reductions:

- The emitter writes the lazy `LET` bindings in dependency order, for repeated values and for
  reductions that do not depend on the binder.
- The key of a binding is the exact structure of the expression, with the names of local binders
  renamed to a common form.
- Branches that are not used are not evaluated, and no binding crosses a temporal boundary.

Point map insertion/replacement:

- On TLC the emitter writes `(key :> value) @@ source`. For a computed source it first takes a
  branch for the empty domain, so errors keep their order.
- For a checked replacement in a fixed map it writes `[source EXCEPT ![key] = value]`.
- An absent key still extends a map that is not fixed.

Shared expressions instantiated under one resolver substitution:

- The resolver copies each original node once for each substitution invocation.
- So lowering keeps the sharing of the DAG (the graph of shared subexpressions) and does not expand
  each incoming edge.

Indexed writes with an unequal literal key after a total literal prefix:

- The emitter writes no overlap assertion for that pair. It keeps the ordered assertions of the
  pairs that it cannot resolve.
- A comparison of literals inside TLC's integer range proves that the keys are disjoint, and the
  errors of earlier keys are not dropped.

Repeated inferred fairness families with identical domains and alpha-equivalent arguments (the same
up to the names of bound variables):

- The emitter keeps the first family only, with its strength, its frame and the full guarded `Next`
  conjunction.
- A family that the emitter cannot prove equivalent stays.

A call whose arguments are only state names, constants and parameters:

- A call stays a call in three cases: the function is recursive, the function has `requires`, or
  its body has more than 200 nodes.
- A state read cannot fail, so the order of evaluation does not matter.

A type check written as a predicate. The forms are:

- a test of each field;
- a `case` over constructors;
- an `all` over a set or a map's keys;
- an `or` of tests;
- a test by equality;
- a call of such a check.

The emitter writes one `\in` of a record set, a function set or a union, or one `\subseteq`, only
when no result and no failure can change. Any other check keeps its source form.

A call argument that can fail and that the body may not read, of a type with no set and no map:

- Talia writes this form with `--strict-tla`, so also on `--engine parity`, which always runs TLC on
  the strict text.
- TLA+ passes an argument by name, so TLC can skip it where native and Z3 evaluate it. The
  generated test makes TLC evaluate it, and it evaluates `c` one time.
- Other types use `c = c`, because only a comparison evaluates a lazy map body or set filter.

Any rule above that moves a string or a field name:

- The module starts with `TaliaNameOrder`, which lists names in the order they would first appear
  without these rewrites.
- Why: TLC compares strings and fields by the order in which it first read each name. This order
  takes part in the result of `CHOOSE` and `pick`, so it must not change.

### Before and after

For a constant set, Talia can compute `set.min` without a recursive accumulator. Consider this
initializer.

```talia fragment
const values = {3, 1, 2}
state low: Int
init { low = set.min(values) }   # the smallest element; an empty set is an error
```

Running `talia compile --out build model.tal` produces the following definition in
`build/Model.tla`. The local names have been shortened for readability.

```tla
\* One CHOOSE over Talia's total value order: no recursive accumulator.
TaliaConstant_0 ==
  LET Extremum(s) ==
    IF Assert(s # {}, "Talia model.tal:3:14: set.min requires a non-empty set")
    THEN CHOOSE x \in s : \A y \in s : ~TaliaValueLess_0(y, x)
    ELSE 0
  IN Extremum(def_values)
```

Because the expression has no free variables, `tla-constant-hoist` lifts it into a zero-argument
definition, `TaliaConstant_0`. TLC evaluates that definition once.

## TLA+ for Apalache

These forms have no `--disable-opt` switch, because the `tla-` names change only the text for TLC.

| Source form | Generated form | Why |
| --- | --- | --- |
| `x ^ e` with a literal `e` | Repeated squares, each bound once with `LET` | The output size is O(log e), not O(e). |

## SMT-LIB for Z3

These forms have no `--disable-opt` switch, because the other names change only the native engine.

| Source form | Generated form | Why |
| --- | --- | --- |
| A conditional store or a map update over a previous collection | The previous collection bound once with `let` | The text no longer doubles with each update. |
| Bounded lists and permutations | Talia writes a solver text that lists candidates up to the authored bound only, streams the permutations, and uses polynomial membership constraints | This form has no enumeration up to the global capacity. |
| Extrema/pick prefixes, list filter/removal lengths, and longest-common-prefix tests | Talia writes one `let` binding inside the next, for each prefix and length | Each growing intermediate is written once and not at every use. |
| Bounded temporal search | The search declares compound formulas that persist from bound to bound, writes forward recurrence clauses, and scopes the loop closure and the fairness obligations | Each new bound adds its position once and does not rebuild the earlier positions. |
| Fair action enabledness and taken relations | Talia writes one action-path encoding, with an independent existential scope for each use | The action is not encoded again, and the two choices are not coupled. |
| Fairness successor-constraint tautology | Talia encodes its effects and omits the serialized `P or not P` value | Diagnostics and the handling of fresh helpers stay, and no logically irrelevant term is written twice. |
