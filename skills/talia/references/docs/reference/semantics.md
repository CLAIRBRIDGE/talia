# Runtime semantics

Talia checks properties against the behaviors a model allows. Which expressions an engine
evaluates depends on the paths it reaches, the order it visits values and any bounds on the
search. These details affect when a runtime error appears and which results survive it.

The [language reference](language.md) defines the syntax. The [CLI reference](cli.md) explains
how to read outcomes and JSON reports.

## Numbers and partial operations

Some operations are defined only for certain inputs. A missing map key, an invalid divisor or
exponent, a choice from a constant empty set or a value outside its declared range causes a
runtime error. Talia reports the source location instead of silently discarding the initial
state, transition or alternative that triggered the error.

### Integers

The language places no fixed width on `Int`, but each engine has implementation limits. An
unguarded counter can generate infinitely many states even when the model has only one integer
variable. Use finite domains, guards and scenario values to bound exploration. A declared range
can narrow `Int` wherever a type is allowed.

| Engine | Representation | Outside it |
| --- | --- | --- |
| TLC 1.7.4 | Java `int`, `-2147483648..2147483647` | `ToolError`, without the Talia source location (texts below). |
| native | Exact checked `i64`, `-9223372036854775808..9223372036854775807` | A literal or scenario parameter outside this range, or arithmetic that overflows it, reports `ToolError` `Talia <file>:<line>:<column>: integer exceeds the native engine's 64-bit range`. |
| Apalache | Unbounded SMT integers | No integer-width error. This intentionally differs from exhaustive TLC/native checking. |

The TLC texts:

- An out-of-range literal reports text such as `TLC can't handle a number this
  big`.
- Computed arithmetic reports text such as `Overflow when computing
  2147483647+1`.
- An out-of-range scenario value in the generated `.cfg` file fails with a Java
  `NumberFormatException`.

TLC does not attach the Talia source location.

Native checks literals, constants, scenario parameters and integer-producing
operations exactly within `i64`. When it meets a value outside TLC's signed
32-bit range, the outcome does not change, and the report adds one
`outside_tlc_range` warning with the first such value and its source location.
TLC cannot cross-check such a model.

```talia fragment
const big = 3000000000 # native: no error; warning outside_tlc_range once the search evaluates it
```

`--engine parity` treats the TLC integer limit as follows:

| TLC result | Native `outside_tlc_range` warning | Parity reports |
| --- | --- | --- |
| Integer-limit failure | Yes | `TLC cannot check`, not a disagreement. |
| Integer-limit failure | No | A parity failure, because native missed the large value. |
| An outcome | Either | Strict outcome parity, as everywhere TLC can produce an outcome. |

Division (`//` or `int.div`) and remainder (`%` or `int.mod`) require a positive
divisor. Division rounds down, as in TLA+ `\div`. The remainder is always in
`0..divisor - 1`.

```talia fragment
const quotient = -7 // 2  # -4
const remainder = -7 % 2  # 1
```

For every integer `a` and positive `b`, the results satisfy
`a == b * (a // b) + a % b`.

`^` and `int.pow` require a non-negative exponent, and `0 ^ 0` is undefined.
Power is right-associative and binds more tightly than prefix `-`, so
`-2 ^ 2 == -4`.

Native and TLC accept state-dependent exponents, while Apalache and Z3 accept a
power only when its exponent is constant after scenario parameters and constants are
substituted. Otherwise the compiler reports the engine-limit message in the
table below, with its source location. `int.abs` and `abs` return the absolute value.

```talia fragment
const floor_div = -7 // 2 # -4: rounds down, not toward zero
const modulo = -7 % 2 # 1: always in 0..divisor - 1
const tower = 2 ^ 3 ^ 2 # 512: 2 ^ (3 ^ 2)
const negated = -2 ^ 2 # -4: -(2 ^ 2)
```

### Declared ranges

An inclusive integer range may appear anywhere a type can appear. In an
expression its type is `Int`, so arithmetic and ordinary `Int` expressions do not
require a conversion.

```talia
param limit: 1..5 # checked once per scenario
const workers = set.of(1, 2)
state count: 0..limit # a bound may read a parameter
state level[workers]: 0..1 # bounds every value of the map

type Message {
  Prepare(ballot: 0..limit) # checked when a Prepare is built
}

state messages: Set(Message) # every element is checked on each write

# the argument is checked at the call, the result on return
fn bump(value: 0..limit) -> 0..limit {
  value + 1
}

init {
  count = 0
  level |-> 0
  messages = {}
}

action tick {
  require count < limit # without this guard, bump(limit) fails its result range
  next {
    count' = bump(count)
    messages' = messages union {Prepare(ballot: bump(count))}
  }
}

action raise(worker: Int) {
  require level[worker] == 0
  next { level'[worker] = 1 }
}

step {
  choose {
    tick
    action {
      choose worker in workers { raise(worker) }
    }
    action { next {} }
  }
}

spec main { run small }

scenario small { limit = 2 }
```

- Both bounds are pure integer expressions: literals, parameters, constants and
  pure helpers. A bound that reads state is a compile error, as is a non-integer
  bound or a non-integer value for the declared state.
- On a fixed-domain state (`state level[workers]: 0..1`) the range bounds every
  value of the map.
- `Set(T)`, `List(T)`, and `Map(K, V)` recursively check their elements, keys,
  and values. Record and message types recursively check every field.
- For a recursive record or message, the checker skips nested values of a record type it is already
  checking. The constructor already checked each nested value's ranged fields and, on Z3, its list
  lengths and map sizes. The same rule applies to values passed as `fn` arguments. Map keys,
  tuple elements and the other fields beside such a part are still checked.
  For example:

  ```talia fragment
  type Tree {
    Leaf
    Node(depth: 0..3, kids: List(Tree))
  }

  fn sample(d: 0..3) -> Tree {
    # the inner Node checks depth 0 when it is built
    # the check of the result does not visit the inner Node again
    Node(depth: d, kids: [Node(depth: 0, kids: [Leaf])])
  }
  ```
- Constructors check ranged fields when the value is built. Pure functions
  check ranged parameters at calls and ranged results when returning. State
  writes check the complete written value.
- A range in a type argument (`Option(0..3)`, `Box(0..3)`) belongs to that
  annotation, so `Box(0..3)` and `Box(Int)` are one type. The range is checked
  where the annotation is checked (state writes, function arguments and
  results), but building the value does not check it. The native message names
  the field.

  ```talia fragment
  state b: Option(0..3) # the range belongs to this annotation of b

  action grow {
    require b != None
    next { b' = Some(b.value + 1) } # Some(4) is built without a check; the write to b fails
  }
  ```

  When `b` is `Some(3)`, `grow` reports `b is outside its declared range` at the
  write.
- If `low > high`, no value is inside the range.
- `--certify-translation` does not support declared ranges yet. It refuses a
  model with a declared range: the certificate of the translation covers only a
  small subset of the language, and the error lists the construct
  (`declared range on state NAME`). `--certify` checks counterexample traces and
  accepts such a model.

The declared range of a state is checked after every write in `init` and every
transition, against the newly written value. Preserved state is not rechecked,
because it was checked when written. The declared range of a parameter is checked
once per scenario, after the authored `assume` declarations. Constructor and function-boundary
checks are evaluated only on reachable paths.

### Contract

A runtime error affects the other jobs of the scenario differently on each
engine:

| Engine | Effect of an error on the other jobs |
| --- | --- |
| TLC, and native under `--tlc-parity` | The error ends the scenario: every job of that scenario reports `ToolError`, never `Holds`, `Counterexample` or `Deadlock`. |
| native (default path) | A job keeps a result found before the error, the error is shown beside it, and the run exits 1. A job with no such result reports `ToolError`. |
| Z3 | Only errors reachable within `--length`, only for the jobs it runs. A refinement error replaces bounded results of other jobs (see [the Z3 paragraph below](#the-z3-engine-and-errors)). |

Talia checks an operation only when execution reaches it. For example, a false `require` ends
the path before any later expression can fail. When several errors are reachable, different
search orders can change which error appears first without changing the outcome.

Native and TLC use `Talia <file>:<line>:<column>: <message>`, with the file name as passed to
the compiler. In `--json` output both put the message in the job's `error` field. If TLC
supplies no Talia diagnostic, the report preserves TLC's wording and identifies locations in
emitted code as "the generated module", as in `of the generated module Model`.

#### Evaluation order

Evaluation order can also determine whether an engine reaches an error at all. Here
`10 // divisor["x"]` fails, but `10 // divisor["y"]` makes `any` true. The compiler flags the
difference with `evaluation_order`.

```talia fragment
const names = {"x", "y"}
const divisor = {"x": 0, "y": 1}

# warning evaluation_order: an engine that visits "y" first stops there with True;
# an engine that visits "x" first reports "division requires a positive divisor"
derived ok = any n in names { 10 // divisor[n] > 5 }
```

TLC and native stop evaluating `any` and `all` as soon as one element decides the result. For
sets of integers, Booleans or enum values, both engines visit the same elements in the same
order. For records, strings, tuples, sets or maps, one engine may reach a failing element before
the other finds a decisive answer.

For a filtered `pick {x in s | p}` with one binder, TLC also stops at the first decisive
element. Native stops early only for integers, Booleans and enum values. For other element types
it evaluates `p` on every element. With two binders it evaluates every pair.

For `any`, `all` and filtered `pick`, the compiler warns when the body can fail
and the elements are neither integers, Booleans nor enum values.

The compiler treats operations outside its fixed list of safe forms as
possible failures. These include arithmetic (`//`, `%`, `^`), map lookups
(`m[k]`), list indexing (`l[i]`), calls and records with ranged fields.

For a library call, the warning points to the call site unless the quantifier occurs in the
library function's `requires` clause. The warning excludes integer overflow in `+`, `-` and `*`,
even though either engine could encounter it first.

Z3 evaluates `p` for every element of a filtered `pick` and encodes `any` or `all` over a large
or state-dependent set as one formula. For any element type, Z3 can therefore report an error
that native and TLC skip. It issues no warning about this difference.

Native, Z3 and TLC evaluate each argument of a function or action at the call,
also when the body does not read it. `enabled` reads the guard only, on all
engines, so it does not evaluate an unused argument.

#### The Z3 engine and errors

The symbolic engine (`--engine symbolic`) reports `ToolError` only for errors reachable within
`--length` in jobs it runs. The diagnostic uses the same
`Talia <file>:<line>:<column>: <message>` format. For temporal properties, Z3 checks the
property's state predicates on states reachable within that bound.

Talia generates a *types-and-ranges job* to check declared ranges and runtime errors. It appears
as `types and ranges` in text and as `<structural>` in the JSON `property` field. Z3 also uses
this job to look for reachable errors in selected invariants, reach goals, assertions and
refinement mappings. The job does not decide whether those properties hold.

If a selected refinement has a reachable runtime error within `--length`, Z3
changes the results of the other selected jobs of the same scenario and spec:

| Result of the other job | After the refinement error |
| --- | --- |
| `BoundedHolds`, `BoundedUnreachable` | `ToolError` |
| A [tautology](#tautologies)'s `Holds` | Unchanged, with its reason. |
| `Counterexample`, `Witness`, `NotChecked`, `Timeout`, `ToolError` | Unchanged. |

The types-and-ranges job reports `NotChecked` and names the jobs with incomplete coverage if it
finds no error in its own checks or the selected bodies but cannot check all selected bodies through
the bound.

#### Errors by engine

The first table lists runtime errors that all verified engines among TLC, native, Apalache and Z3
report as `ToolError`. The second shows where their behavior differs. "Not verified" means that neither the code nor
a test settles the engine's behavior for that row yet. Each message is the text
after `Talia <file>:<line>:<column>: `. The unroll bound and the list
maximum of the symbolic engines are described in
[Lists on the symbolic engines](#lists-on-the-symbolic-engines).

**Errors that every verified engine reports as `ToolError`**

| Case | Location | Message | Notes |
| --- | --- | --- | --- |
| State value outside its declared range | The range annotation | `<state> is outside its declared range` | Apalache: with the native text. |
| Parameter outside its declared range | The range annotation | `<param> is outside its declared range` | Apalache: `ToolError` (`Found a deadlock`: the false assumption leaves no initial state). |
| Function argument outside its declared range | The argument | `<param> is outside its declared range` | Apalache: with the native text. |
| Function result outside its declared range | The returned expression | `<function> return value is outside its declared range` | Apalache: with the native text. |
| Non-recursive `requires` is false | The call | `call to '<function>' violates requires` | TLC and native: on direct calls, function values, collection callbacks, and expanded helpers. |
| `map[key]` with an absent key | The lookup | `map lookup key is absent` | Apalache: reported through a located runtime invariant. |
| `%` or `int.mod` with a divisor `<= 0` | The operation | `modulo requires a positive divisor` | Apalache: for a literal or computed divisor, reported through a located runtime invariant. Z3: for a literal or a computed divisor. |
| `//` or `int.div` with a divisor `<= 0` | The operation | `division requires a positive divisor` | Apalache: for a literal or computed divisor, reported through a located runtime invariant. |
| `^` or `int.pow` with a negative exponent | The operation | `power requires a non-negative exponent` | Apalache: reported through a located runtime invariant. |
| `0 ^ 0` or `int.pow(0, 0)` | The operation | `0 ^ 0 is undefined` | Apalache: reported through a located runtime invariant. The base may read state. |
| `l[i]` with an index outside the list | The indexing | `list index is out of range` | Apalache: not verified. |
| `list.remove_at` with an index outside the list | The call | `list.remove_at index is out of range` | Apalache: not verified. |
| `list.index_of` of an element that is not in the list | The call | `list.index_of element is absent` | Apalache: not verified. |
| `set.max` or `set.min` of an empty set | The call | `set.max requires a non-empty set` (or `set.min`) | Apalache: not verified. |
| `list.max` or `list.min` of an empty list | The call | `list.max requires a non-empty list` (or `list.min`) | Apalache: not verified. |
| `list.longest_common_prefix` of an empty set | The call | `list.longest_common_prefix requires a non-empty set` | Apalache: not verified. |
| `list.bounded(s, n)` with `n < 0` | The call | `list.bounded length must be nonnegative` | Apalache and Z3: not verified. |
| `functions.to_list(f, len)` with `len < 0` | The call | `functions.to_list length must be nonnegative` | Apalache and Z3: not verified. |
| `functions.to_list(f, len)` when a key in `0..len - 1` is absent | The lookup in the library | `map lookup key is absent` | Apalache and Z3: not verified. |
| `choose` over a constant empty set, in `init` or a transition, alone, nested or beside other alternatives | The domain expression | `choose has no candidates (empty choice)` | Apalache: with the native text. |

**Errors where the engines differ**

| Case | Location | Message | TLC and native | Apalache | Z3 |
| --- | --- | --- | --- | --- | --- |
| Mapped abstract state outside its declared range, with `refines` (without `refines` no engine checks it) | TLC: the range annotation; native and Z3: the mapping | `<state> is outside its declared range` | `ToolError` | `ToolError`, with the native text | `ToolError` on the types-and-ranges job. The refinement job reports `ToolError` unless it already found a counterexample, in which case it keeps `Counterexample`. |
| Constructor field outside its declared range | The field value | `<field> is outside its declared range` | `ToolError` | `Counterexample` of `TaliaTypeOK` if the value reaches state. | `ToolError`. |
| Recursive `requires` is false | The self-call | `recursive call to '<function>' violates requires` | `ToolError` | Checked in each unrolled level. | Checked in each unrolled level. |
| Recursive measure is negative | The self-call | `recursive call to '<function>' has a negative decreases measure` | `ToolError` | Checked in each unrolled level. | Checked in each unrolled level. |
| Recursive measure does not drop | The self-call | `recursive call to '<function>' does not decrease` | `ToolError` | Checked in each unrolled level. | Checked in each unrolled level. |
| Structural recursive argument is not smaller | The self-call | `recursive call to '<function>' does not structurally shrink parameter '<parameter>'` | `ToolError` | Checked in each unrolled level. | Checked in each unrolled level. |
| Symbolic recursion bound is exhausted | The self-call | `recursive unroll bound was exhausted for '<function>'` | Not applicable. | Located assertion in the level-zero operator. | Reachable partial-operation check. |
| Symbolic recursion bound is unknown | The function declaration | `recursive function '<function>' is not supported on <engine> yet: <reason>` | Supported. | Located compile error. | Located job error. |
| Native recursion exceeds 2,048 nested self-calls | The self-call | `recursive evaluation exceeded the depth limit of 2048 calls` | Native `ToolError`. TLC has no depth limit | Not applicable. Bounded unrolling is used. | Not applicable. Bounded unrolling is used. |
| `^` or `int.pow` with a non-constant exponent | The operation | `power with a non-constant exponent is not supported on <engine> yet` | Supported by TLC and native. | Rejected before execution with `<engine>` = `the Apalache engine`. Scenario parameters and constants count as constant. | Rejected before execution with `<engine>` = `the symbolic engine (Z3)` (the engine is `--engine symbolic`). Scenario parameters and constants count as constant. |
| Symbolic list maximum is unknown | The list expression or state write | `not supported on <engine> yet: cannot compute the longest length of <list>: <reason>` | Supported by TLC and native. | Located compile error with `<engine>` = `the Apalache engine`. | Located job error with `<engine>` = `the symbolic engine (Z3)`. |
| `pick` of a set with no element to choose | The `pick` | `pick has no element to choose (empty set)` | `ToolError` | `pick` is rejected before execution (not supported on the Apalache engine yet). | `ToolError` for an enumerable finite operand. A non-enumerable operand is rejected at the `pick` with `not supported on --engine symbolic yet: pick from a set without an enumerable finite domain`. |
| `list.first` or `list.rest` of an empty list | The call | `list.first requires a non-empty list` (or `list.rest`) | `ToolError` | `list.first` is not reported. `list.rest` fails earlier with the range limit of Apalache (see below), at the place of the range. | `ToolError`. |
| `choose` over a dependent set that is empty | None | None | No error. The alternative is disabled, as `\E x \in {}` is in TLA+. | Same. | Same. |
| Pattern `choose` with no matching element | None | None | The alternative is disabled. | Same. | Not verified. |

A choice domain is *constant* when it reads no state, no action or update
parameter, and no enclosing `choose` binder. Constants,
parameters, literals and pure helpers may appear in it. Any other domain is
*dependent*:

```talia fragment
state pending: Set(Int)

action fail_always {
  # constant domain: empty is an error, "choose has no candidates (empty choice)"
  choose x in {} { next {} }
}

action serve {
  # dependent domain: when pending is empty, this alternative is disabled
  choose x in pending { next { pending' = pending - {x} } }
}
```

- In a transition, an empty dependent domain disables only that alternative. If
  no alternative remains, the usual deadlock rules apply.
- In `init`, a domain that reads an enclosing `choose` binder may be empty for
  some outer values. Those paths produce no initial state, while the other paths
  still do.

TLC follows the native explorer here because the backend guards each constant
domain with `IF domain # {} THEN domain ELSE Assert(FALSE, message)`. Without the
guard TLC would treat `\E x \in {}` as false. A sole empty choice would then be a
`No next state actions defined` error in breadth-first search and a pass in
depth-first search, and an empty alternative would silently disappear.

Every state-reachable range is a recursive conjunct of `TaliaTypeOK`, including
ranges inside tuples, messages, records, sets, lists, and map keys or values. TLC also
emits assertions at constructors, function boundaries, and state writes. Those
assertions keep the source location and make a reachable violation a
`ToolError`, as on native, and not an ordinary counterexample of a user
invariant. Apalache ignores `Assert`, so it uses the plain recursive
predicates in `TaliaTypeOK`. Ranged values remain `Int` in its type annotations.

**Ranges on Apalache.** A range `low..high` with a bound that reads a state or a
binder is checked in a membership test, in `set.size`, and in some quantifiers.
In any other form the job is `ToolError` with `not supported on the Apalache
engine yet: a range whose bound is not a constant, in a form where Apalache
builds the set`, at the place of the range. Native and TLC check every form.

**Runtime errors on Apalache.** Apalache reads TLC's `Assert(P, message)` as
`P`, so Talia turns every reachable runtime check into a hidden Boolean state
flag plus an invariant saying that the flag is never set. Talia
maps a violated runtime invariant back to the check's source location and
message, so the error is the same located error as on native. Examples of such
checks are a division by a value that is not positive, a lookup of a missing key, and a
`choose` from a constant empty set.

The checks cover these places:

- `init` and steps;
- map values, image values and filter predicates;
- derived values, and constants that a property reads;
- the callbacks of `list.map` and `list.filter`, and a function passed as an
  argument;
- step invariants;
- a spec's `constraint`, `action constraint` and `view`.

They also apply with `allow Deadlock`.

- A runtime error that also disables the step, such as a missing key or a zero
  divisor in a guard, is reported as that error and not as a deadlock.
- A step-invariant job and a `refines` job on Apalache also check the declared
  types and the runtime errors.
- Power still requires a constant exponent because Apalache's bounded encoding
  cannot expand a state-dependent exponent.

The contract fixtures in `tests/fixtures/contracts/` include the following
cases. See `tests/fixtures/contracts/cases.json` for expected outcomes and
TLC messages.

| Operation | Fixture names |
| --- | --- |
| Range checks | `range_*` |
| Missing keys | `absent_lookup*` |
| Modulo | `modulo_*` |
| `list.first` and `list.rest` | `list_empty*` |
| Empty choices | `*empty_choice*` |

#### A false `assume`

A false [assumption](modules-and-refinement.md#assumptions) stops the native run with a
diagnostic at the source location. Z3 and Apalache report the same message, even with
`allow Deadlock` on Apalache. On TLC, every job in the scenario reports a tool error with that
message and location.

### Lists on the symbolic engines

Apalache and Z3 need an upper bound on list length to unroll a structurally recursive function.
They generate one copy of the body per possible argument element plus the base case. An
`--inductive` check can start in any typed state, so it has no such length bound.

For [bounded symbolic checks](../learn/symbolic-checking.mdx), Talia derives the bound from
literal and scenario lengths, concatenation, operations that preserve or shrink a list, slices
with nonnegative bounds, finite set conversions and state-list growth over the requested steps.
For example, this queue can grow to length `N` in `N` steps.

```talia fragment
state queue: List(Int)

init { queue = [] } # length 0

action enqueue(msg: Int) {
  next { queue' = queue + [msg] } # one element longer on each step
}
```

A list held inside a state record, tuple, map or set is bounded the same way. The
state is tracked by the longest list it holds, through whole writes, `|->`
writes and entry writes such as `m'[k] = v`, so `table[k]` and `box.values`
have the bound of `table` and `box`. Guards may make this estimate smaller in
principle, but the analysis is allowed to retain a sound larger bound.

Z3 represents every list with one capacity, the largest bound of the model, so a
larger bound makes every list term of the encoding larger. Recursive calls bind
their arguments with `let`, so an unrolled call shares the previous level's
term instead of copying it.

`--inductive` on Z3 does not accept a state that holds a list. An inductive
pre-state is arbitrary, so no model-level maximum length exists, and a guessed
capacity would prove the invariant only for short lists. The run reports the
located unsupported message in the table.

There is no recursion-unroll flag and no fallback capacity. If a reachable list
maximum cannot be derived, the symbolic engine reports the located unsupported
message in the table. If a list in a Z3 run grows past the capacity that the analysis computed, the
run reports `ToolError` `list exceeds the computed symbolic capacity of N`,
although the analysis is meant to prevent this. Exhausted recursion is a separate error
(`recursive unroll bound was exhausted for 'F'`).

## Temporal properties and fairness

A temporal property must hold on every infinite behavior that satisfies the spec's fairness
clauses. A behavior can *stutter* by taking a step that changes nothing. To count toward
fairness, a step must be allowed by `A` and change at least one variable in its *fairness
frame*. The default frame includes all state variables. The clause `on (x, y)` restricts it to
the listed variables (see [fairness clauses](language.md#fairness-clauses)).

- Weak fairness (`fair A`) requires infinitely many such steps if `A` stays enabled from some
  point onward.
- Strong fairness (`strong fair A`) requires infinitely many such steps if `A` is enabled
  infinitely often.

[Fairness](../learn/fairness.mdx) shows how the choice affects liveness reports.

`A` here is the action as the step takes it. If the step reaches `A` only inside a
`when` guard, `A` is enabled only while the guard holds, and a step of `A` is one
the step allows. This differs from TLA+'s plain `WF_vars(A)`,
which looks at `A` alone:

```talia
state ready: Bool
state n: 0..1

init {
  ready = False
  n     = 0
}

action work {
  next { n' = 1 - n }
}

action wait {
  next { ready' = ready } # changes nothing: ready stays False
}

step {
  when ready { work } else { wait } # work is only reachable when ready
}

temporal work_happens {
  eventually { n == 1 }
}

spec main {
  fair work # work is never enabled through the step, so this forces nothing
  expect Counterexample for work_happens # the run stutters at ready = False
}
```

Running `talia check` on `work_happens` finds a run that stutters in the initial state. Although
`work` could run on its own, the guard in `step` blocks it while `ready` is false.

| Fairness condition | When the action counts as enabled |
| --- | --- |
| TLA+ `WF_vars(work)` | The action can change the frame on its own. |
| Talia `fair work`, emitted as `WF_vars(work /\ Step)` | The action can change the frame through an allowed step. |

Native and Z3 follow the emitted TLC condition. If your TLA+ spec relies on
`WF_vars(A)` while the step guards `A`, apply fairness in the port to an
action the step takes unguarded.

| Engine | Temporal properties | Outcome when no counterexample is found |
| --- | --- | --- |
| native | Searches the whole reachable graph for a fair loop that breaks the property. | `Holds` |
| TLC | Emitted as `PROPERTY`, with `WF_vars` and `SF_vars` conjuncts in the spec formula. | `Holds` |
| Apalache | Not checked: `NotChecked`. | Not applicable. |
| Z3 | Searches for a lasso of up to `--length N` steps. | `BoundedHolds`, shown as `no counterexample up to N steps`. This result is inconclusive and is never `Holds`. |

A *lasso* is a path that ends by looping back to an earlier state.

- **native:** Builds the whole reachable graph, adds a tableau (an automaton for
  the negated property) and searches for fair strongly connected components.
  States that a `constraint` or `action constraint` stops (see
  [Spec constraints and views](#spec-constraints-and-views)) are left out of the
  graph. A top-level `always` with a state-level body is checked at those states
  too, by a scan of the found states.
- **Z3:** The lasso is a run of up to `--length N` steps whose last state equals
  an earlier one, with the property false on it and every fair clause met on its
  loop. Stopped states are left out of the lasso, as on native. A top-level
  `always` with a state-level body is checked at each depth before the lasso,
  also at a stopped state. A refined spec's mapped abstract fairness is checked
  by the same bounded-lasso method.

### Steps in temporal properties

To say `x` grows forever, write a primed read inside `always { eventually { ... } }`:

```talia fragment
temporal grows {
  always { eventually { x' > x } } # x grows again and again; a step with no change does not count
}
```

If the run can stop changing `x` and stutter forever, `grows` has a
counterexample that ends in `stutters forever`.

A step in a temporal property is read only in `always { eventually { S } }`
and `eventually { always { S } }`. A step that changes no state variable is
never an `S` step:

| Property | A step that changes no state |
| --- | --- |
| `always { eventually { S } }` | Does not count as an `S` step. The property needs infinitely many steps that change some state and satisfy `S`. |
| `eventually { always { S } }` | Is allowed. Such steps may go on forever. |

Native, TLC and Z3 check these forms exactly. Apalache reports them as
`NotChecked`, as it reports every temporal property.

In TLA+, the two forms are `[]<><<S>>_vars` and `<>[][S]_vars`, where `vars` is
the tuple of every state variable of the flattened model.

An action name in `S` is an exact step predicate, as in a step invariant. An
evaluation fault in `S` on a step that changes state is a located `ToolError`.

| Engine | Where it evaluates `S` | On a step that changes no state |
| --- | --- | --- |
| Native | On every edge of the state graph that changes state, before the liveness search. With `symmetric` (see [symmetry](language.md#symmetry)), the search stores one canonical copy of each group of symmetric states (a symmetry quotient). `S` is then checked on the real next state of the stored copy, not on the canonical copy of that next state. | `S` is not evaluated. |
| Z3 | At lasso position `i`, on states `i` and `i + 1`. The last position reads the state that equals the loop start. For an action name in `S`, `choose` tries every value: the step counts when some `choose` value matches it (the values are bound existentially). | `S` is not evaluated. |
| TLC | As TLA+ `[]<><<S>>_vars` and `<>[][S]_vars`. | For `<>[][S]_vars`, `S` is evaluated, and TLC stops when `S` has an error on such a step. |

### Tautologies

A tautology holds on every behavior, so Talia can decide it without consulting the model. For
example, universal quantification over an empty set is always true.

```talia fragment
temporal vacuous {
  all n in set.empty() { eventually { x == n } } # no n: true for every run
}
```

`talia check` reports it as:

```report excerpt
✓ vacuous holds
  always true: holds whatever the model does, so it checks nothing
```

Engines differ in how they recognize tautologies.

- Native and Z3 recognize a tautology when the negated formula simplifies to
  false. They do not prove arithmetic facts, so a body such as
  `always { x >= 0 || x < 0 }` is checked against the model as usual.
- TLC stops its temporal preprocessing (TLC message 2253).
- All three report `Holds`, with the text line "always true: holds whatever the
  model does, so it checks nothing" and the JSON `reason` `"tautology"`. Z3
  reports `Holds` here, not `BoundedHolds`, because no search is needed.

Exceptions and details:

- Deadlocks and errors:
  - A reachable deadlock does not change this result.
  - A run-time error elsewhere in the scenario does not change it on TLC,
    `--tlc-parity` or Z3.
  - On the default native path, a run that `--property` limits to such a
    property fails when the search meets an error.
  - An `always` property that fails before a run-time error is a
    `Counterexample` on native and Z3.
- TLC and `--engine parity`:
  - TLC reports no state count for such a job, so `--engine parity` does not
    compare state counts for it.
  - A single property that joins an `always` part and a part that is always
    true, `always { A } && <always true>`, is an error on TLC. The text tells
    you to write the `always` part as its own property or to use native or Z3.
    `--engine parity` lists it under "TLC cannot check".

## Spec constraints and views

A `constraint` sets a boundary for exploration, such as a counter limit. A view controls which
states the search treats as equivalent.
[Scale up a model](../learn/scale-up-a-model.mdx#reduce-the-states-in-the-model) compares both
techniques with symmetry.

<!-- figure:ConstraintStoppedFigure -->

When a `constraint` or `action constraint` fails, the search checks the resulting state without
exploring its successors. This *stopped state* does not count as a deadlock.

- **`constraint c`** (a Boolean `derived` value `c`): the search checks every
  reached state against the properties, including an initial state. It then
  looks for the next states only when `c` is true. The report counts the
  stopped states of each `constraint` on its own line,
  `constraint NAME: N states not expanded`. A state that fails two constraints
  is counted for both.
- **`action constraint e`** (a step expression `e`, which can read primed
  names): the search judges each transition by `e`. A transition for which `e`
  is false is still taken, and the state that it reaches is checked against the
  properties (invariants, step invariants on that transition, reach witnesses)
  but is not expanded, as with `constraint`. Such a state is not a deadlock, and
  the distinct-state count leaves it out unless an allowed transition also
  reaches it. The report does not count it on a `constraint` line. TLC's
  `ACTION_CONSTRAINT` does the same.
- **`view v`**: the search uses equality of the derived value `v` as the
  visited-state key. Two states with the same `v` count as one state. See
  [View safety](#view-safety).

```talia fragment
state x: 0..5

derived below_two = x < 2

spec main {
  constraint below_two # x = 2 is reached and checked, but not expanded
}
```

When `x` counts up by one from 0, the report has this line:

```text
constraint below_two: 1 states not expanded
```

| Engine | `constraint` and `action constraint` | `view` |
| --- | --- | --- |
| native | Applied during graph construction and simulation. | Applied to the visited-state key. |
| TLC | Emitted as `CONSTRAINT` and `ACTION_CONSTRAINT`. | Emitted as `VIEW`. |
| Apalache | Encoded in each authored step (details below). | Not applied. |
| Z3 | Encoded in each authored step (details below). | Not applied. |

- **native:** Stopped states are property-checked but excluded from the
  distinct-state count, as in TLC. A normal result under a `view` needs a view
  that is proved safe.
- **TLC:** The `CONSTRAINT`, `ACTION_CONSTRAINT` and `VIEW` operators are
  generated. A liveness result under a view is always conditional.
- **Apalache:** `constraint` is conjoined with each authored step in the emitted
  specification. For `action constraint` the module has a Boolean variable
  `talia__action__stopped`, which is false at the start. A model step requires
  `talia__action__stopped` to be false and sets it to the negation of the action constraint. If the
  constraint fails, the engine checks the target state but allows no further model step from it. The
  emitted step also has the ordinary stutter branch, which leaves the variable
  unchanged, so a stopped state does not create a bounded-path deadlock.
- **Z3:** `constraint` is conjoined with each encoded authored step. For
  `action constraint` each depth has a stop flag with the same rule as
  Apalache's. The implicit stutter branch leaves the flag unchanged and does not
  evaluate the action constraint.
- **`view` on Apalache and Z3:** Not applied, because bounded search does not
  merge states: it unrolls N steps and does not keep a set of visited states.
  The job has `view.applied` false. On Z3, a run-time error inside
  the view expression is reported, as on the other engines.

Native and TLC use the same constrained graph for safety jobs.
Apalache and Z3 can therefore find a bounded counterexample that native or TLC
misses because a view merged two states. See [View safety](#view-safety).

### Temporal properties on stopped states

Native and Z3 first try to rewrite a temporal formula as a top-level `always { P }` with a state
predicate `P`. They check that predicate even at states stopped by a constraint. TLC, `--tlc-parity`
and `--engine parity` deliberately skip the rewrite, so TLC can report `Holds` where native reports
`Counterexample`.

```talia fragment
state x: 0..5 # x counts up from 0; the constraint below_two stops x = 2

temporal stays_small {
  !eventually { x >= 2 } # native rewrites this to always { !(x >= 2) }
}
```

| Path | `stays_small` |
| --- | --- |
| native (default) and Z3 | `Counterexample`, which ends at the stopped state `x = 2`. |
| TLC, `--tlc-parity` and `--engine parity` | `Holds`. On `--tlc-parity` the report adds that stopped states were not checked. |

- The rewrites are simple identities: `!eventually { P }` becomes
  `always { !P }`, and `Q || False` becomes `Q`. After these rewrites, the engine checks a top-level `always` with a state predicate at every discovered state, including stopped states.
- Every other formula is checked only on the states that the constraint does
  not stop, on all paths. Examples are `always { x < 2 } || eventually { x == 9 }`,
  and a formula under a function call or a quantifier.
- Such a job can pass, and the report then says that stopped states were not
  checked (JSON `reason`: `stopped states not checked`).

### View safety

A view is safe when merging states with the same view value cannot change any
answer. Talia proves some views safe, flags unsafe ones, and marks the rest
unknown.

```talia fragment
state shown: 0..3
state counter: 0..9 # hidden: the view leaves it out

derived public_view = shown # states with the same shown are merged

spec with_view {
  view public_view # safe only if nothing that matters reads counter
}
```

<!-- figure:ViewSafetyFigure -->

A view keeps one state for each view value. Roughly, a view is safe when
the variables that it hides can never affect a guard, a write or a checked
property. In the example above, `with_view` is safe if no guard, write or
property reads `counter`.

The exact statement: a view is safe when two reachable states with the same
view value act the same for every check: the same property values, the same type
check, the same enabled steps, and steps that the checks see the same way to two
states that again act the same.

Talia can prove some views safe, but no exact rule works for every model. An unproved view may still
be safe.

A view has one of three states:

| State | When | Result |
| --- | --- | --- |
| Proved safe | The view is a tuple or a record of state variables, and each variable that it leaves out meets one of two conditions (listed below the table). | The normal result. |
| Proved unsafe | The native search finds two reachable states with the same view value that an invariant or a `reach` tells apart. | Every check of the spec reports an error (`ToolError`) with the two states. |
| Unknown | The rule does not prove the view safe, and the search finds no such two states. | A result marked `conditional on an unverified view NAME`. The check fails with exit 1 (details below). |

For an unknown view:

- The search keeps one state per view value and labels the result
  `conditional on an unverified view NAME`.
- Without `--unverified-view`, the check fails with exit 1.
- With `--unverified-view`, the mark does not fail the check: the verdict is
  compared with `expect` as usual, and the run can exit 0. The mark stays in
  the text and in the JSON.

A variable that a proved-safe view leaves out meets one of two conditions:

- it never changes after `init`; or
- all three hold: no property, guard, argument, written value, constraint or
  fairness clause reads it; it cannot fail its type; and no spec with a temporal
  property or fairness writes it.

The compiler also gives the warning `view_hides_state` when one of these reads
state that the view hides:

- a property, a guard, a `choose` set, an assertion or a call argument;
- a write to state that the view keeps.

The compiler checks only actions that `step` runs.

The report names each view once. A view that is proved safe:

```report excerpt
view shown (spec with_view): proved safe
hidden_write.tal, spec with_view: 5 states, 4 transitions (native)
✓ flipped is reachable
```

A view that is unknown (not proved safe, no witness of unsafety found):

```report excerpt
view v is not proved safe: action go reads y, which view v hides (tautology_guard.tal:16); the results of spec main under it are conditional
✗ small: Holds, conditional on an unverified view v                tautology_guard.tal:28
```

A view that is proved unsafe:

```report excerpt
view capped (spec with_cap): not safe; the checks of this spec report the witness
merge_count.tal, spec with_cap: 3 states, 3 transitions (native)
✗ types and ranges: expected Holds, got ToolError            merge_count.tal:45
  view capped is not safe for spec with_cap: two reachable states with the same view value differ in invariant never_three
  kept:    x = 2 (invariant never_three = true)
  dropped: x = 3, reached by inc from x = 2 (invariant never_three = false)
The search keeps one state for each view value, so the results of spec with_cap would be those of the state that it keeps.
✗ never_three: expected Holds, got ToolError                 merge_count.tal:28
```

Z3, Apalache and `--simulate` do not apply a view. Their results are about the
model without the view, so they have no conditional mark.

When the view is not proved safe, native uses the ordered search, so the
conditional result does not depend on the number of workers.

In a temporal trace, `kept by view V` marks a jump to the representative that the search retained
for two states with the same view value. The model never executed that jump.

To replay a temporal counterexample under a view, Talia starts at the initial
state and repeats the actions and arguments from the search. Two concrete states
can share a view value but allow different steps.

If the reached state behaves differently from the representative the search
kept, the trace marks the switch as `kept by view V`. Replay continues from
that representative. Every other transition is a step of the model.

A loop can close on the view value even when its final state differs from its
first state. In that case the switch appears at the end of the loop.

The example in `tests/fixtures/live_cov/view_live.tal` keeps `a` and `b` in
view `v` but hides `h`, which only `flip` changes. Talia can't prove this
view safe.

Run the following command and look for the `reaches_corner` job under
`view_unfair`.

```sh
talia check --unverified-view view_live.tal
```

```report excerpt
✗ reaches_corner: expected Holds, got Counterexample, conditional on an unverified view v  view_live.tal:48
  0 init (view_live.tal:8)
     a: 0
     b: 0
     h: 0
  1 flip (view_live.tal:36)
     h: 0 → 1
  2 kept by view v
     h: 1 → 0
  ↺ loops to step 0
  lasso replayed: state 0 is an initial state, the 2 steps are steps of the model, the loop closes at step 0, each fairness condition holds on the loop, and the run breaks reaches_corner
  diagnosis: under view v, a step `kept by view v` goes from the state that the model reaches to the state that the search kept for the same view value: the run leaves the model there, or the loop closes on the view value and not on a state
```

The model reaches `h = 1` by `flip`, and the search kept the state with `h = 0` for
the same view value, so the loop closes there by the step `kept by view v`.

When the view is proved unsafe, as the view `capped` of `merge_count.tal` is, the
job is a `ToolError` and has no trace. Its diagnosis names the step
(`talia check --unverified-view merge_count.tal`):

```report excerpt
✗ reaches_three: expected Counterexample, got ToolError      merge_count.tal:32
  diagnosis: under view capped, a step `kept by view capped` goes from the state that the model reaches to the state that the search kept for the same view value: the run leaves the model there, or the loop closes on the view value and not on a state
```

### TLC under a view

Talia marks every TLC liveness verdict under a view as conditional, even for a view it can prove
safe. Equivalent properties can receive different verdicts, and changing the order of actions in
`Next` can change the result. Native keeps every step.

Two details of TLC's implementation explain the difference. The first concerns the *tableau*, an
automaton that tracks a temporal formula along a run.

- Under `VIEW`, when a temporal property needs a tableau, TLC evaluates the
  state predicates of that property on the generated successor. It evaluates all
  other state predicates, including `ENABLED` for fairness, on the state that it
  keeps. Two properties that are equivalent on the model can thus get different
  verdicts under one view.
- TLC also keeps at most one liveness edge from a state to each view value, once
  that value is in its behaviour graph. Its liveness verdict can thus depend on
  the order of the actions in `Next`, even for a safe view.

A TLC counterexample loop under a view closes on the view value, not on a state.
The printed states do not show which actions the loop takes or which are enabled
in it, and the diagnosis of the trace says so.

## Cost warnings

Talia warns when a construct is likely to be very slow:

```talia fragment
const orders = list.permutations(1..10) # warning: 10! = 3,628,800 lists
```

Cost warnings use the normal check-time warning mechanism, appear in text and
JSON reports with a source location, and never change a program's meaning or a
verdict.

- **`list.permutations(S)` (`large_permutations`):** Warns when a statically
  known upper bound on the size of `S` exceeds 9. Bounds can come from finite
  element types, finite ranges, constants, or local bindings. An unknown bound
  or a bound of at most 9 produces no warning. For example,
  `list.permutations(1..10)` reports:

  ```text
  list.permutations(1..10) has up to 10! = 3,628,800 elements; every engine enumerates them
  ```

- **Dependent mapped updates (`large_dependent_product`):** Warns when
  dependent fragments expand into more than 1,000 combined paths (exactly 1,000
  does not warn). The source location points to the mapped update's transition,
  and fragments are listed in authored order. For example:

  ```text
  mapped update advance expands into 1024 paths (fragments left(), right()); its size grows with their product
  ```

  Talia compiles independent mapped fragments as a conjunction of their
  separate alternatives. Independence requires that fragments write disjoint
  variables, bind different names, and never read another fragment's bindings
  (fragments that bind the same name are not independent). Dependent fragments
  keep their expanded relation. For two fragments:

  | Fragments | Example | Size of the relation |
  | --- | --- | --- |
  | Independent | `left()` writes `a` and binds `v` and `right()` writes `b` and binds `w` | The sum of their alternatives. |
  | Dependent | `left()` and `right()` both bind `v` | The product of their alternatives. |

  A fragment is an `update` call inside one `next`, such as `left()`. See
  [actions, updates, and writes](language.md#actions-updates-and-writes). The
  factored form is in [optimizations](optimizations.md).

## Engine lowering and implementation notes

How individual engines lower constructs from the [language reference](language.md):

- **`map.sum_on`:** Native evaluates the sum in a loop. TLC lowers to
  `FoldFunctionOnSet(+, 0, m, keys)` from `TaliaFunctions`. Apalache uses
  `ApaFoldSet` with integer addition and a zero accumulator. Z3 unrolls a finite
  cover of the keys and sums each present key once. It supports enumerable
  sets, finite element types/refinements, bounded integer ranges, and fixed map
  domains. A key set without a provable finite cover is a check-time error.
- **`pick` reachability in generic functions:** In a generic function, a type
  variable covers the argument types of reachable calls, while a type variable
  inside a parameterized type such as `Option(a)` counts as holding every type.
- **Parameterized types (`Option`, generic `type`):** The checker creates a
  separate concrete message type for each used application, including nested
  applications. Generated names contain `__`, are valid TLA+ identifiers, and
  are recorded in the generated-name table.
- **Generic functions:**

  | Engine | Generic functions |
  | --- | --- |
  | TLA+ text and native execution | Erase these types. |
  | Apalache | Annotations name them `a`, `b`, and so on in first-appearance order. Apalache retains type variables while unrolling bounded direct recursion. |
  | Z3 (the symbolic engine) | Specializes functions at their concrete call-site types, including bounded direct recursion. |
  | Lean certificate (`--certify-translation`) | No helper function is in the subset that it covers: it lists each one as an unsupported construct, `helper function declaration <name>`. |

- **Function arguments (higher-order functions):**

  | Engine | Function arguments |
  | --- | --- |
  | TLA+ text | Writes named operator arguments or `LAMBDA` and declares operator parameters with arity placeholders. |
  | Apalache | Annotations retain the operator type. |
  | Native | Applies the operator directly. |
  | Z3 (the symbolic engine) | Specializes a concrete helper body for each function argument, including direct recursive calls. Refuses a lambda inside a lambda that reads a name of the outer lambda (`value has no symbolic binding`). |
  | Lean certificate (`--certify-translation`) | Lists each helper function as an unsupported construct. |

- **Symbolic recursion unrolling (Z3 and Apalache):** Apalache and Z3 unroll
  direct recursion to a bound derived from the model, as
  [Engine restrictions on recursion](functions-and-types.md#engine-restrictions-on-recursion)
  states.
- Native temporal and refinement-fairness jobs use Emerson and Sistla's
  permutation-annotated quotient. A cycle in an ordinary orbit graph may end
  at a permuted copy of its start. That can make two different instances
  look like the same one in a fairness check.

  Each edge records the permutation from its target representative to the
  concrete successor. To check fairness over a symmetric index set, the
  engine follows one index through the inverse permutations in a threaded graph.

  To recover a real loop of the unreduced model, Talia decodes the lasso
  into concrete states and repeats it up to the order of the accumulated
  permutation.
