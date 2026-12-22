# Language reference

A Talia model describes how a system can change and which properties you want to check.
You can vary the size of the model or the fairness assumptions for a check without
rewriting the actions.

<!-- figure:ModelAnatomyFigure -->

The counter below starts at zero. We want to check that it can reach its limit and that
it can never exceed it. The example sets the limit to 2.

```talia
type Phase {
  Idle
  Busy
}

param limit: Int
state count: 0..10
state phase: Phase

init {
  count = 0
  phase = Idle
}

action advance {
  require count < limit
  next {
    count' = count + 1
    phase' = if count' == limit { Busy } else { Idle }
  }
}

step {
  choose {
    advance
    next {}
  }
}

invariant bounded { count <= limit }
reach reached_limit { count == limit }

scenario small { limit = 2 }

spec main {
  run small
  expect Holds for bounded
  expect Witness for reached_limit
}
```

## Declarations

The compiler uses four expression levels to determine which values a declaration can read.

1. **Constant:** never changes (`const`, `param`).
2. **State:** reads one state without changing it (`derived`, `invariant`, `reach`).
3. **Step:** relates two adjacent states, `x` and `x'` (`action`, `update`, step invariants).
4. **Temporal:** talks about infinite runs (`temporal`).

This distinction lets the compiler reject misplaced primes and temporal operators before it
starts a checking engine.

<!-- figure:ExpressionLevelsFigure -->

| Form | Meaning |
| --- | --- |
| `type Name { ... }` | Enum, record, or message type. |
| `type Name(a, b) { ... }` | Parameterized record or message type. Lowercase names are type variables. |
| `Option(Type)` or `Type?` | Optional value type, available in every model. |
| `param name: Type` | Constant whose value a scenario supplies. |
| `param Name: Type` | A module type parameter, fixed by each `inst`. |
| `const name = value`, `const name: Type = value` | Model-wide constant, optionally checked against an explicit type. |
| `derived name = expression` | Named state-level expression, evaluated in the state where it is read. |
| `state name: Type` | Scalar state. |
| `state name[keys]: Type` | Fixed-key state map. |
| `fn name(args)` with optional `requires` and `decreases`, then `{ value }` | Pure helper. Direct recursion is supported. |
| `action name(args) { ... }` | One transition or a group of transitions. |
| `process name(set) tracks state: Type start Stage { ... }` | A stage for each member of a set. See [Processes](modules-and-refinement.md#processes). `start Stage` is optional. |
| `update name(args) { ... }` | Reusable writes, called only inside `next`. |
| `assume name { expression }` | A condition on parameters and constants, checked at the start of each run. See [Assumptions](modules-and-refinement.md#assumptions). |
| `init { ... }` | Initial state assignments. |
| `step { ... }` | Top-level action selection. |
| `invariant`, `reach`, `temporal` | Safety, reachability, and temporal properties. |
| `scenario name { ... }` | Literal parameter values. |
| `spec name { ... }` | Sets fairness and symmetry assumptions, expected outcomes, allowances and scenarios. If you omit the spec, Talia supplies `spec main {}`. |

A `derived` declaration gives a short name to a state expression you want to
reuse, like a computed property. Write it at top level with no parameters (use
`fn` for a parameterized calculation, or `let` for a block-local value). It may
read state, parameters, constants, functions, and other derived values.

Talia computes `at_limit` whenever you read it. In `next` or a step invariant, `at_limit` tests
`count == limit` before the step and `at_limit'` tests `count' == limit` afterward. You cannot
assign `at_limit' = True` because derived values have no storage. Dependencies between derived
values must be acyclic.

<!-- figure:DerivedExpansionFigure -->

```talia fragment
param limit: 1..10
state count: 0..10
state phase: Phase
derived at_limit = count == limit # shorthand for a state expression

fn clamped_add(n: 0..10, delta: 0..10) -> 0..10 {
  if n + delta > 10 { 10 } else { n + delta }
}

action bump {
  require !at_limit # pre-state: count != limit
  next {
    count' = clamped_add(count, 1)
    if at_limit' { phase' = Busy } # post-state: count' == limit
  }
}

invariant reaches_limit_in_bounds {
  at_limit' => count' == limit # primed derived read in a step invariant
}
```

### Range types

A range type such as `0..10` is an `Int` that Talia checks stays inside fixed
bounds:

```talia fragment
state count: 0..10 # reads as Int, must stay in 0..10

action add_five {
  # from count = 6 this writes 11, and the run stops with
  # "count is outside its declared range"
  next { count' = count + 5 }
}
```

**Where allowed:**

- state, parameter, and constant declarations;
- record and message fields;
- collection element, key, and value types;
- the parameters and results of a named `fn` or lambda.

**When checked:**

- A value of a range type reads as `Int`, and an `Int` may be assigned to a
  range type.
- Talia checks the range when the value is built, passed, returned, or written.
- Talia checks the range of a constant and of a parameter before the search.

A range inside a function type is a compile error:

```talia fragment
fn twice(f: fn(Int) -> Int, x: 0..1) -> Int { f(f(x)) } # accepted: the range is on the parameter x
# fn apply(f: fn(0..1) -> Int) -> Int { f(0) }         # error: a range inside the type fn(0..1) -> Int
```

```text
a range in a function type is not checked yet; write the range on the parameter or the result of the function that is passed
```

## Values and collections

Talia has integers (`Int`), Booleans (`Bool`) and strings (`String`). You can declare
enums and messages or supply type arguments to a parameterized type such as `Option(Node)`.

Use `Set(T)` for distinct elements, `List(T)` for a sequence or `Map(K, V)` for
values indexed by keys. A tuple such as `(Node, 0..3)` has at least two fixed
positions, each with its own type. Writing `(value)` groups the expression. It does not create a one-element tuple.

| Form | Meaning |
| --- | --- |
| `{a, b}`, `{}` | Set literal and empty set. |
| `[a, b]`, `[]` | List literal and empty list. |
| `{key: value}`, `{:}` | Map literal and empty map. A key that is written two times is an error: a compile error for constant keys, a located runtime error for computed keys. The update form and `map.insert` replace a key. |
| `{..map, key: value}` | Map update. |
| `{key in keys \|-> value}` | Map from keys. |
| `{item in items \| predicate}` | Set filter. |
| `{value for item in items}` | Set image. |
| `{value for item in items \| predicate}` | Image of only the items that satisfy the predicate. |
| `[item in items \| predicate]` | List filter. It keeps order and duplicates. |
| `[value for item in items]` | List image. It keeps order and duplicates. |
| `[value for item in items \| predicate]` | Image of the list items satisfying the predicate. |
| `(left, right)` | Tuple literal. |
| `tuple.0`, `tuple.1` | Zero-based tuple position access. |
| `list[index]` | Zero-based list lookup. |
| `list[start:stop]` | Zero-based slice with clamped bounds. Either bound may be omitted. |
| `map[key]` | Map lookup. |
| `record.field` | Access to a record field, or to a field that every constructor of a message type has. |

Use `union`, `intersect`, `-` (difference) and `subseteq` for sets. Parenthesize expressions
that mix set operators. For lists, `+` concatenates two lists.

The membership operators `in` and `notin` work on sets, lists and maps. In each case,
`x notin s` means `!(x in s)`.

| Right side | `x in right` asks |
| --- | --- |
| a set | is `x` an element of the set |
| a list | is `x` an element of the list |
| a map | is `x` a key of the map |

For the full function names and examples, see [Sets](builtins.md#sets),
[Lists](builtins.md#lists) and [Maps](builtins.md#maps). When the first argument identifies
the collection type, most functions also accept [prefix-free calls](builtins.md#prefix-free-calls).

### Tuples

A tuple can serve as a map key when you need more than one value to identify an entry.
For example, a directed link has a source and a destination. Using that ordered pair as
the key lets you connect two nodes in one direction without changing the reverse link.

```talia fragment
type Node {
  N1
  N2
}

param target: (Node, Node)

const nodes = {N1, N2}
const pairs = {(from, to) for from in nodes, to in nodes}

state link[(Node, Node)]: Bool

init { link |-> False }

action connect {
  choose (from, to) in pairs {
    require from != to
    next { link'[(from, to)] = True }
  }
}

step { connect }

reach connected { link[target] }

scenario forward { target = (N1, N2) }
```

The fixed map has four keys, one for each ordered pair of nodes. To build a set of
those same pairs, use a set image as in `pairs`. Talia has no `\X` operator.
The guard excludes links from a node to itself, so only two of the four entries can change.

The scenario asks whether the link from N1 to N2 can become active. A scenario can supply
a tuple whenever each element is a valid scenario literal.

You can also use tuples as map values, record or message fields, and state variables.
Functions can take tuples as arguments and return them.

### Lists

A `List(T)` is a finite ordered sequence of elements of one type, used for
queues, logs, and buffers. Indexing is zero-based, and an out-of-range index is
a located runtime error. Slices such as `xs[1:]`, `xs[:n]`, and `xs[a:b]` use
Python bounds: negative bounds count from the end, bounds are clamped, and an
empty or reversed interval returns `[]`.

```talia fragment
const pending = [1, 2]
const extended = list.append(pending, 3) # [1, 2, 3]
const combined = extended + [4, 5] # [1, 2, 3, 4, 5]
const first = list.first(combined) # 1
const remaining = combined[1:] # [2, 3, 4, 5]
const last_two = combined[-2:] # [4, 5]: a negative bound counts from the end
const count = list.length(combined) # 5
const includes_three = list.contains(combined, 3) # True
```

`list.first` and `list.rest` are partial. Either one on an empty list is a
located runtime error in both TLC and the native explorer.

### Strings

Strings support `\n`, `\r`, `\t`, `\"`, and `\\`. A physical newline is not
part of a string, so a line break inside a string reports `string not closed on this line`.

```talia fragment
const greeting = "say \"hi\"\n" # say "hi", then a newline
```

### Built-in functions and members

[Built-in functions](builtins.md) lists the numeric, collection and option functions
and explains member access, value order, prefix-free calls and name shadowing.

For floor division use `//`. Talia has no `/` operator.

### Picking one element

Use `choose` to explore alternatives and `pick` when an expression needs one value.

| Talia | Meaning | TLA+ equivalent |
| --- | --- | --- |
| `choose x in s { ... }` | Take a separate branch for each element. | `\E` in an action |
| `pick s` or `set.pick(s)` | Return one fixed element. The same set always gives the same result. | `CHOOSE` |
| `pick {x in s \| p}` | Return one fixed element satisfying the predicate. | `CHOOSE` with a predicate |

```talia fragment
const nodes = {1, 2, 3}
const leader = pick {node in nodes | node > 1} # 2
const any_node = pick nodes # 1
```

For a given set, `pick` always returns the same element. It chooses the smallest value
according to these ordering rules.

1. **`Int`, `Bool`, and enum values** rank in their own order: numbers by size,
   `False` before `True`, enum values in declaration order.
2. **Strings** rank after enum values, by first appearance in the model (in
   checker declaration order, left to right). A string that is a TLA+ name
   (letters, digits, and `_`, with at least one letter) or a numeral (`0`, or
   digits without a leading zero up to 2147483647) ranks before other strings,
   because TLC reads every name of a module before any string. First appearance
   breaks ties inside each group. Talia compares message constructors by treating their names as
   strings.
3. **Records** compare field by field in declaration order. Record fields, like
   strings, rank by first appearance in the model.

```talia fragment
const first = pick {"b", "a"}    # "b": "b" appears first in the model
const name = pick {"x y", "y1"}  # "y1": a TLA+ name ranks before other strings
const color = pick {Blue, Red}   # Red, when type Color declares Red before Blue
```

Talia encodes this order in the generated TLA+ so that TLC's `CHOOSE` selects the same element.
Folds in `talia:functions` use this order too, and `functions.inverse` keeps the first key for
each value.

Non-ASCII strings keep their usual place in the order. TLC prints non-ASCII characters as `?`,
so Talia cannot tell whether TLC distinguishes them.

TLC controls the order of these names.

| Kind | Names |
| --- | --- |
| TLA+ syntax | Keywords and operator symbols |
| Output module | `Model` or the name passed to `--module` |
| Modules Talia writes or extends | `Integers`, `FiniteSets`, `Sequences`, `Functions`, `TLC`, `TaliaNameOrder` |
| Enum values | TLC names such as `Color_Red` |

If a reachable `pick`, fold or `functions.inverse` compares values whose type can contain one of
these names, every engine reports the name and the reason. The name can occur as a `String`
value, a record field or a message constructor.

  ```text
  $ talia eval model.tal 'pick {"Integers", "x"}'
  <eval>:1:7: the string "Integers" cannot take part in Talia's order of names: Talia's TLA+ text can use this name as a module or definition name before the order of names is set. The pick at <eval>:1 compares values that can hold it.
    help: use another string
  ```

Unused functions, including library functions, cannot trigger this error. The check also
excludes order-independent sums (`functions.sum`, `functions.sum_on` and `dyadic.sum`). The
[engine lowering notes](semantics.md#engine-lowering-and-implementation-notes) explain how the
check follows generic type variables.

`pick` lowers to `CHOOSE x \in s : TRUE`, and `pick {x in s | p}` to
`CHOOSE x \in s : p`. A set with no element to pick is a located runtime error
at the `pick`, with the same text on TLC, native and Z3.

| Engine | How it evaluates `pick` |
| --- | --- |
| Native | With one binder over integers, Booleans or enum values, evaluates `p` in order up to the first element where it holds, so a `p` that fails on a later element does not fail. Over other sets, see [the order of evaluation](semantics.md#contract). |
| TLC | Evaluates `p` in order up to the first element where it holds, as native does. |
| Z3 | Evaluates `p` on every element, so it reports the error of a `p` that fails on a later element. Supports constant and enumerable finite operands, and reports a located limitation when the set has no enumerable finite domain. A state-dependent operand whose elements hold a set or a map is a located limitation, unless the operand is a filter over a constant set. |
| Apalache | Reports `pick` as not supported yet. |

Talia treats `pick` as a keyword only when an operand follows on the same line.
The spelling `pick(1)` still calls an action or function named `pick`.

A branch cannot supply an expression's value. If you use `choose` where an
expression belongs, the error suggests `pick`.

### Quantifiers

Use `all` when every item must pass a test and `any` when one match is enough.
Both require a finite domain. A binder visits each element of a set or list.
Repeated list elements leave the result unchanged.

| Form | Every item | At least one item |
| --- | --- | --- |
| Binder over a set or list | `all x in items { p(x) }` | `any x in items { p(x) }` |
| Callback over a set | `all(items, fn(x) { p(x) })` | `any(items, fn(x) { p(x) })` |

```talia fragment
invariant ordered_pairs {
  # later binders can read earlier ones
  all left in values, right in 1..left {
    left >= right
  }
}

invariant has_ready {
  any node in nodes { status[node] == Ready }
}
```

Separate multiple binders with commas. Talia nests them from left to right.
In `ordered_pairs`, the second range depends on the first value. When both
names use the same domain, you can share it.

```talia fragment
invariant all_pairs {
  all left, right in values { (left, right) in pairs }
}
```

Binder lists work in `all`, `any`, `choose` and set images. Each binder can
also be a constructor pattern.

A choice needs a complete combination of values. In the next example, the
first domain contains workers, but if none has a task the action is disabled.

```talia fragment
action pick_pair {
  # If workers = {1, 2} and tasks_for = {1: set.empty(), 2: set.empty()},
  # the first binder matches 1 and 2, but tasks_for[w] is empty for both.
  # No complete (w, t) pair exists, so pick_pair is disabled (0 transitions, not an error).
  choose w in workers, t in tasks_for[w] {
    next { assigned' = t }
  }
}
```

Without a binder, `all values` and `any values` take a `Set(Bool)` or `List(Bool)`. You can pass a
literal, a state variable or a computed value. For a Boolean map, collect the
values into a set first.

```talia fragment
invariant all_flags_set {
  all {flags[node] for node in nodes}
}
```

Talia evaluates every element of a literal before calling `all`. If the state
variable `selected` holds a missing key, the first rule below still attempts
the lookup. The second stops as soon as the membership test fails.

```talia fragment
# The braces contain two Boolean values, not a list of binders.
invariant unsafe_lookup {
  all {selected in table.keys, table[selected] > 0}
}

invariant safe_lookup {
  selected in table.keys && table[selected] > 0
}
```

Set filters and maps from keys also accept binder lists. Their result element or
key is the tuple of bound values in binder order:

| You write | Result |
| --- | --- |
| `{left in xs, right in ys \| predicate}` | type `Set((Left, Right))` |
| `{left, right in nodes \|-> False}` | type `Map((Node, Node), Bool)` |
| `{(left, right) in pairs \| left != right}` | a tuple-pattern binder remains one binder: this filters the original pair values |
| `{a in S, b in T(a) \|-> e}` | in a map from keys, the domain of a later binder may read an earlier binder. The keys are the tuples `(a, b)` in binder order |

Three bodies may contain `let` bindings: the block after the binders in `all` or
`any`, the body after `|` in a set or list filter or filtered image, and the body
after `|->` in a map from keys. The bindings are local to the block, and the final
expression of the block is the value of the body:

```talia fragment
const floor = 1
const ceiling = 3
const values = {1, 2, 3, 4}
const selected = {value * 10 for value in values | {
  let above_floor = value > floor # local to this block
  above_floor && value <= ceiling # the block's value: keep this item?
}} # {20, 30}
```

Braces after quantifier binders always start the body block. Braces immediately
after `|` or `|->` in a comprehension also start a block:

| You write | Talia reads |
| --- | --- |
| `{x in xs \| p}` | a set filter |
| `all x in xs { p }` | a quantifier: the braces are its body block |
| `all {x in xs \| p}` | `all` with no binder over the set filter `{x in xs \| p}` |

In square brackets, `[x in xs | p]` is a list filter, and `[x in xs]` is a
one-element list whose element is the membership expression.

For pure functions (`fn`), local bindings (`let`), generics, higher-order
functions, recursion, message types (`type` / `case`), `Option`, and records,
see [Types, functions, and recursion](functions-and-types.md).

## Actions, updates, and writes

An action describes one atomic step. As in
[States and actions](../learn/states-and-actions.mdx#actions), `require` determines which paths
are enabled and `choose` selects an enabled alternative. A false `require` disables a path,
whereas a false `assert` reports a failed check.

Each path ends in a single `next` block or calls another action. Unprimed names read the state
before the step. Primed names such as `x'` refer to the state afterward. Variables omitted from
`next` keep their values without an `UNCHANGED` list, so `next {}` explicitly leaves the entire
state unchanged.

```talia fragment
# reusable writes; called only inside next
update finish_round() {
  rounds' = rounds + 1
}

action work {
  require pending > 0 # false: this path is disabled, not a failure
  next {
    pending' = pending - 1
    if pending' == 0 { phase' = Idle } # a write under a condition, no new edge
    finish_round() # adds rounds' = rounds + 1 to this step
  }
}
```

`if` inside `next` picks a value in one transition, while `when` splits the action into
separate transitions:

- `if condition { value } else { value }` is an expression.
- Inside `next`, `if` applies writes under a condition and adds no edge. `else`
  is optional there.
- `when ... else ...` splits an action into transitions.

```talia fragment
action tick {
  when count < 3 {
    next { count' = count + 1 } # one transition, enabled while count < 3
  } else {
    next { count' = 0 }         # another transition, enabled when count >= 3
  }
}
```

After a case arm's `->`, braces always start an expression block. A set result
therefore needs two brace pairs:

```talia fragment
fn selected(enabled: Bool) -> Set(Int) {
  case enabled {
    True  -> { {1, 2} }
    False -> { {} }
  }
}
```

### Action statements

| Statement | Meaning |
| --- | --- |
| `require condition` | Disables this path when the condition is false. |
| `assert name { condition }` | Checks this action path without disabling its transition. Each name is a selectable property job whose default expectation is `Holds`. |
| `let name = expression` | Binds an immutable local for the rest of the path. |
| `next { x' = value ... }` | Simultaneous writes. `next {}` is an explicit unchanged transition. Two writes of one target on one path, also in one branch of an `if`, are the error `overlapping updates to NAME; first write at ...`. Writes in different branches are legal. |
| `action { statements }` | An inline alternative, normally inside `choose`. |
| `choose { selection ... }` | Selects one listed action, inline action, or nested choice. |
| `choose name in set { statements }` | Selects an element of a finite set and binds it. An empty constant set is a runtime error. An empty set that depends on state or on a binder disables the alternative. |
| `choose Constructor(fields) in set { statements }` | Selects only matching constructor values and binds their fields. No match disables the alternative. |
| `when condition { ... } else { ... }` | Splits an action into guarded alternatives. Each later branch includes the negation of every earlier condition. |
| `action_name`, `action_name(args)` | Invokes a named action as the path's transition. |

**Writes.**

- Bare names on every right-hand side and index in one `next` read the state
  before the step. State that `next` omits keeps its value.
- A state target may be written at most once per path. Whole-map and indexed
  writes to the same root cannot overlap.
- Indexed targets may have any depth: `cache'[p][a] = value` updates the inner
  map. In the TLA+ text, Talia writes it as a `[cache EXCEPT ![p][a] = value]`
  update.
- Sibling paths such as `cache'[p][a]` and `cache'[p][b]` may appear together.
  Identical paths, or one path that is a prefix of another, overlap, and the
  error names the first write's location.

**Groups.** An action whose body only chooses other actions is a group. Traces
name the innermost action it selects, and `fair group` covers the whole group:

```talia fragment
action work {
  choose {
    tick   # a trace step shows tick, not work
    toggle
  }
}
spec main { fair work } # fair to tick and toggle together
```

### Enabledness

The Boolean predicate `enabled X` tests whether the current state allows a path
through an action, an action group or `step` on which all guards hold.
You can use it in properties, state-reading functions and conditions in
`require`, `when` or `if`.

Supply arguments to test one instance, as in `enabled serve(p)`. To check whether
any server can run, quantify over the possible arguments.

```talia fragment
invariant some_server_can_run {
  any p in procs { enabled serve(p) }
}
```

The compiler constructs the guard of the action:

- It includes `require` and `when` conditions, alternatives and finite `choose`
  binders, constructor patterns, invoked actions, and guards in updates called
  inside `next`.
- The compiler warns if `enabled` refers to an action unreachable from `step`. The enabledness test
  checks only the guard, so the action's writes would never run.

Plain `enabled` counts a `next {}` (no-change) step as enabled, and has no
frame form corresponding to TLA+ `ENABLED <<A>>_v`. For example, CoffeeCan can
model termination as a stuttering action:

```talia fragment
action termination {
  require bean_count() == 1
  next {}
}

temporal terminates { eventually { enabled termination } }
```

At one bean, `enabled termination` is `True` because `next {}` is a real path.
`fair termination` uses another enabledness. Fairness counts only transitions
that change the fairness frame, so this stuttering action is never
fairness-enabled.

For `fair a`, a guard on the path to `a` in the step counts: `a` is
fairness-enabled only in a state where the step can take `a`. A step on another
path that has the effect of `a` also counts as a step of `a`. See
[What "enabled" means](../learn/fairness.mdx#what-enabled-means) and
[Temporal properties and fairness](semantics.md#temporal-properties-and-fairness).

The parser uses the position of `enabled` to distinguish a test from a call.

- `enabled` is a keyword only before an operand on the same line, so
  `enabled(value)` can still call a function or action named `enabled`:

  ```talia fragment
  fn enabled(n: Int) -> Bool { n > 0 }        # valid function name
  invariant ok { enabled(1) && enabled work } # call vs. keyword before operand
  ```

- The keyword is not allowed in constants, assumptions, scenario values,
  initialization values, or range bounds:

  ```talia skip=compile-error
  const c = enabled work      # error: enabled is allowed only in state predicates, action guards, derived values, and state-reading fn bodies
  init { flag = enabled work } # same compile error
  ```

- An action may not test itself, and a cycle through enabledness is an error:

  ```talia skip=compile-error
  action a {
    require enabled b
    next { x' = 1 }
  }
  action b {
    require enabled a # error: enabled forms a cycle: a requires enabled b, and b requires enabled a
    next { x' = 2 }
  }
  ```

### Assertions

A false `require` is a guard: it disables the action path,
and Talia reports no failure. A false `assert` does
not constrain the path, but Talia reports a `Counterexample` for that assertion's
job, and the trace ends with the action step that reached the assertion. Assertions
may read action parameters and earlier `let` and bound `choose` names, including
inside `when` and nested `choose` blocks. Assertion names are unique within a
file and can be selected like invariant names or used in a spec expectation:

```talia fragment
action deliver(message: Message) {
  choose peer in peers {
    require connected[peer]
    let expected = pending[peer]
    # does not disable the path; false gives a Counterexample for this job
    assert delivers_expected { message == expected }
    next { delivered'[peer] = message }
  }
}

spec main {
  # assertion failure is a property failure, not a tool error
  expect Counterexample for delivers_expected
}
```

An `assert ok` in an action of a module is a job of each instance of the
module, so `check`, `expect` and `--property` take `a.ok` and `cs.ok`:

| You write | Job name | Notes |
| --- | --- | --- |
| `assert ok` in `cell.tal`, with `inst a = cell()` | `a.ok` | |
| `assert ok` in `cell.tal`, with `inst cs[i in D] = cell()` | `cs.ok` | A failing job names the index of the call, such as `cs[1].ok`, or `os[0].bs[1].ok` for a nested instance. |
| `assert ok` in the entry file | `ok` | An assertion written in the entry file keeps its bare name, also beside `a.ok`. |
| `--property 'cs[0].ok'` | none | The index is not part of a property name, so this is an unknown property. |
| `assert ok` beside `invariant ok` in one module | none | The error `duplicate property name a.ok`. |
| `check a.nothing` | none | A name that is not a member of an instance is the error `instance a has no name nothing`. |
| `assert ok` in a module under `maps` | `a.ok`, `cs.ok` | A job with the same names. It checks the steps of this model against the calls of the module's `step` block (see [Refinement mappings](modules-and-refinement.md#refinement-mappings-maps)). |

An assertion failure is a violation of a property of the model. It is distinct
from a located tool error caused by an invalid model operation such as an absent
map key, an out-of-range write, or division by zero.

### Choice in initialization

An initializer may use the bound choice form. Every state variable must be
assigned exactly once on every path, and each selected value produces one initial
state.

```talia fragment
const teams = {1, 2}
state target: Int
state ready: Bool

init {
  choose team in teams {
    target = team
  }
  ready = True
}
```

### Environment actions

Prefix an action with `env` when an external actor performs it:

```talia fragment
# the customer pays when they choose; the system cannot force it
env action customer_pays(order: Int) {
  next { paid'[order] = True }
}

spec main {
  # check warns: a spec should not assume that the environment acts
  fair customer_pays(1)
}
```

Marking an action `env` leaves its transitions unchanged. The one exception concerns
[process groups](modules-and-refinement.md#processes). A group action such as `step { worker }`
skips its `env` members. If a spec assumes fairness for an environment action, either directly
or through a group, `check` warns about the `fair` clause.

For `process` stage machines, multi-file `use` imports, stateful and indexed
`inst` components, `assume`, and refinement (`refines` / `maps`), see
[Processes, modules, and refinement](modules-and-refinement.md).

## Step invariants

A [step invariant](../learn/properties.mdx#step-invariants) reads a value after a transition.
For example, `count' >= count` requires the counter never to decrease.

Talia checks every generated transition that changes at least one state variable, even when the
successor is a state it has already visited. It considers all state variables after expanding
instances into plain state. Explicit `next {}` transitions and implied stuttering leave every
variable unchanged, so Talia skips them.

An invariant that reads a step invariant by name, at any depth, is a step
invariant too. Only an invariant, an `action constraint` and the step part of a
temporal property can read a step invariant. A read in a `reach`, a `derived`
value, a `fn`, an `assume` or an action guard is a compile error: `p is a step
invariant: it reads the state after the step, so only an invariant or an action
constraint can read it`.

For an instance `a`, the step invariant `a.P` holds whenever the step leaves
the instance unchanged. Otherwise the step must satisfy `P`. The same rule
applies to the job and to any expression that reads the invariant.

For example, suppose two counters each require `n' > n` in a step invariant
named `grows`. When only the second counter advances, `a.grows` still holds
for the first. A mapped instance uses its mapped values, and `a[i].P` uses
the state at index `i`.

```talia fragment
# counter.tal: state n, action inc { next { n' = n + 1 } }, invariant grows { n' > n }
inst a = counter()
inst b = counter()
step {
  choose {
    a.inc
    b.inc # this step leaves a.n unchanged, so a.grows holds on it
  }
}
```

A temporal property reads a step invariant of an instance by its position:

| Position of `a.P` | Meaning |
| --- | --- |
| under `always` | the state of the instance is unchanged, or `P` |
| under `eventually` | the state of the instance changed, and `P` |
| under a negation `!` | the two meanings above swap |

The same rule holds for a primed value in a temporal property of a module, and
for the name of an entry invariant that reads `a.P`. Under `==`, `!=` and `<=>`
the read is taken as `(A && B) || (!A && !B)`, with each side read by its own
position.

A read of `a.P` is a compile error ("a step invariant cannot be
read here") in these places:

- the condition of an `if` or `case`;
- the value of a `let`;
- the domain of `all` or `any`;
- an index;
- another expression, such as a call argument, a tuple or a collection.

The same rule holds for an invariant of the entry that reads a step invariant of
an instance, such as `invariant q { a.up }`, and for an invariant that reads `q`:

```talia fragment
invariant q { a.up }                       # accepted: the step invariant is the whole value
# invariant r { if a.up { ok } else { True } } # error: a step invariant cannot be read here
```

```talia fragment
invariant decision_final {
  decision' != decision => decision == NoDecision
}

fn kind(node: Node) -> Kind { nodes[node].kind }
invariant no_new_source {
  all node in Node { kind(node)' == Source => kind(node) == Source }
}
```

In an invariant, a prime asks for the value of an expression after the transition. Its position
determines which parts of the expression read the next state.

The examples use four state variables (`x`, `a`, `b` and `selected`) and two
functions (`kind` and `foo`).

Watch what happens to a bound value such as `node` or a local `let` name
such as `i`. Neither changes during a step.

| Written | Result | Write instead |
| --- | --- | --- |
| `phase'[x']` | The next `phase` at the next `x`. | |
| `phase'[x]` | The next `phase` at the current `x`. | |
| `phase[x]'` | Error: "phase[x]' is ambiguous: the prime also applies to x". | `phase'[x']` or `phase'[x]` |
| `phase[0]'`, `phase.size'`, `(phase[0])'` | Warning. `talia fmt` rewrites it. | `phase'[0]`, `phase'.size` |
| `kind(node)'` | The result of `kind` at `node`, in the next state. | |
| `kind'(node)` | Error: "kind is a function and has no next state; only its result changes; write kind(node)'". | `kind(node)'` |
| `kind(selected)'` | Error: the prime would also apply to `selected`. | `kind(selected')'`, or `let i = selected` and `kind(i)'` |
| `(a + b)'` | Warning: "the prime applies to a and b; …". | `a' + b'` |
| `foo(a + b)'` | Error: "foo(a + b)' is ambiguous". | `foo(a' + b')'` for the next values, or `let i = a + b` and `foo(i)'` for the current values |
| `foo(i)'`, with `let i = a + b` | Accepted: `i` does not change within the step. | |
| `i'`, with `let i = a` | Error: "i is a let value, fixed when it is computed". | `a'`, or `derived i = a` and `i'` |
| `count()'` | Error: "count() has no arguments, so it is not primed". | `derived count = ...` and `count'` |

A **bound value** is a name that does not change within one step: `p` in
`all p in procs` is the same value before and after the step. Constants,
parameters, scenario constants and `let` names behave the same way. **`talia fmt`
rewrites warnings and leaves errors alone**: it reports each prime error at its
original location and does not change the file.

- **Canonical spelling:** Put the prime directly after the state or derived
  name: `phase'[0]`, `phase'.size`, and `summary'.field`.
- **No silent reach into state:** A prime never reaches silently into a state
  read written on the same line. `kind(node)'` stays canonical because `node` is
  a bound value, while the trailing prime still evaluates the function body in
  the next state.
- A trailing prime leaves calls such as `foo(0)'`, `foo(p)'` and `foo(i)'` unchanged
  when `p` is bound and `i` is local.
- A parenthesized expression that reads no state gets no warning. For example,
  `talia fmt` leaves `(k + 1)'` alone when `k` is constant.
- **Call arguments that read state:** For `foo(a + b)'`, the compiler reports
  both choices rather than rewriting.
- **Indexes and slices:** A trailing prime is ambiguous when an index or slice
  bound on the path to the state name reads state, a derived value, or a
  function result. The same rule applies inside a longer chain such as
  `cells[x].field'`. For a compound index, the diagnostic writes every
  next-state read explicitly: `phase[x + 1]'` suggests `phase'[x' + 1]` or
  `phase'[x + 1]`. Literal and constant indexes, parameters, scenario constants,
  and bound values are constant within the step, so their trailing prime
  spelling remains a warning that `talia fmt` can rewrite.
- A local `let` binding follows the same rules as a quantifier binding, even if it
  reads state. Given `let i = x`, the formatter rewrites `phase[i]'` as `phase'[i]`
  after a warning. Neither `foo(i)'` nor `(i + 1)'` re-evaluates the binding.
- Writing `i'` is an error because the local name has no next-state value.
  The diagnostic expands the binding with each state read explicitly primed.
  To re-evaluate the expression in the next state, use a top-level `derived`.
- Prime the result of a call. For `kind'(node)` the compiler suggests `kind(node)'`. For a
  zero-argument call such as `count()'`, it suggests a `derived` declaration.
- **Inside `next`:** Only state names may be primed, so indexed writes remain
  `phase'[0] = value`. When a write calculation needs a compound expression,
  name an intermediate value with `let`.
- **Rewrites are checked:** A successful prime rewrite is checked against the
  TLA+ lowering of the original property.

- **A smaller frame:** A smaller TLA+ frame is expressed in the body, as in
  `decision' != decision => ...`.
- **An action call tests the exact transition:** Its guard must hold in the
  before-state, its writes must equal the after-state, and every unwritten state
  must be unchanged.
- **`choose`:** A `choose` matches when at least one choice produces that
  after-state.

An action call in a step invariant can compare a concrete step with a mapped one.

```talia fragment
# this model has: action seek(offset: Int) and
# inst file = fs() maps { ... }
invariant matching_action {
  # the step is seek(offset) of this model, so it must also fit
  # the action seek(offset) of the mapped instance file
  seek(offset) => file.seek(offset)
}
```

Here `seek(offset)` tests the concrete action. The call `file.seek(offset)` tests the
instance's action against the mapped states before and after the step. For an indexed
instance, use `file[node].seek(offset)`.

Only step invariants and [steps in temporal properties](#steps-in-temporal-properties)
can use actions as values. Elsewhere the diagnostic directs you to a step invariant.
A `reach` property reads a single state and cannot contain primes.

`enabled action` is different: it is a Boolean predicate of the current state,
not a test of the current transition. An invariant that only mentions an action
under `enabled` remains a state invariant and is checked in the initial state.

## Scenarios

A `scenario` plugs concrete parameter values (such as `limit = 2` or
`nodes = {A, B}`) into a parameterized model so the checker has a finite model
to explore. A parameterized model needs at least one scenario for each spec it
checks. Scenario bindings accept integer, Boolean, string, enum-constructor,
finite set, and record literals with no copy-update and literal field values.
Every parameter is bound exactly once. Scenarios cannot bind state or constants,
and there are no defaults or inheritance.

```talia fragment
type Mode {
  Fast
  Safe
}

param count: Int
param enabled: Bool
param mode: Mode
param selected: Set(Int)

scenario small {
  count = 2
  enabled = True
  mode = Safe
  selected = {0, 1}
}
```

To evaluate a constant expression under a scenario's parameter bindings from the
command line, use `talia eval`. See [Eval](cli.md#eval).

## Properties and specs

A property describes a claim about the model. Use `invariant` to check reachable states or
steps, `reach` to look for a witness and `temporal` to reason about infinite runs.

A `spec` sets the conditions of the check (`constraint`, `view`, `fair`, `symmetric` and
`allow Deadlock`) and the expected outcomes (`expect`). For example, the same property may fail
without fairness and hold under a fair spec in the same file.
[Properties](../learn/properties.mdx) walks through examples.

Temporal properties compose `always { formula }` and `eventually { formula }`.
Nesting expresses leads-to and eventually-always patterns:

```talia fragment
temporal request_completes {
  always { requested => eventually { completed } }
}

temporal eventually_stable {
  eventually { always { stable } }
}
```

A finite quantifier with a temporal body must have a constant domain. Temporal
operators are not allowed in ordinary expressions.

### Steps in temporal properties

In a temporal property, a step predicate compares the state before a transition
with the state after it. Use primes for the values after the step.

| Formula | When it holds |
| --- | --- |
| `always { eventually { S } }` | Infinitely many steps satisfy `S`. |
| `eventually { always { S } }` | From some point on, every step satisfies `S`. |

As in a step invariant, `serve(id)` tests whether the step matches that action.
The predicate `enabled X` still tests a single state. To say that `x` increases
infinitely often, compare its two values as in `grows_forever` below.

```talia fragment
temporal resets_forever { always { eventually { reset } } } # the action reset, infinitely often

temporal grows_forever { always { eventually { x' > x } } } # x grows infinitely often

temporal each_is_served_forever {
  all id in ids { always { eventually { serve(id) } } }
}

temporal settles { eventually { always { x' == x } } } # from some point, x never changes
```

A step that changes no state variable is never an `S` step: it does not count
for `always { eventually { S } }`, and `eventually { always { S } }` allows it.
An action whose `next` writes nothing, or writes the values already there,
therefore never satisfies `always { eventually { pause } }`. How each engine
evaluates `S` (including the case where `S` has an evaluation error on a step
that changes no state: native answers the property, TLC stops with the error) is
in [Steps in temporal properties](semantics.md#steps-in-temporal-properties).

- *TLA+ note:* This is TLA+'s `[]<><<S>>_vars` and `<>[][S]_vars`, with `vars`
  every state variable of the model after each instance is expanded into plain
  state.

Keep both step forms at the top level of the property. You can combine them with state-level
temporal formulas using `&&`, `||`, `!`, `=>` and finite quantifiers. You cannot put them inside
another `always` or `eventually`, even indirectly through a named temporal property, or pass them as
function arguments. TLC checks
actions in temporal formulas only in these forms:

```talia fragment
temporal ok { ready => always { eventually { inc } } } # accepted: the step form is at the top
# temporal bad { always { ready => always { eventually { inc } } } } # error: the step form is inside always
```

Elsewhere a prime or an action name is an error:

| You write | Message |
| --- | --- |
| `temporal t { eventually { x' > x } }` | "temporal properties read a step only in always { eventually { ... } } or eventually { always { ... } }; a property about every step is an invariant that reads x'" |
| `temporal t { always { ready => always { eventually { inc } } } }` | "always { eventually { ... } } over a step must be at the top of the temporal property, not inside always, eventually or a call" |
| `temporal b { always { a } }`, where `a` reads a step | "a reads a step, so it must be at the top of the temporal property, not inside always, eventually or a call" |
| `temporal t { always { eventually { serve } } }` | "action serve needs arguments in this temporal property" |

Talia rejects `<>[][A]_v` as a spec part. Write fairness with `fair`.

| Engine | Steps in temporal properties |
| --- | --- |
| Native | Checked. Under `symmetric` (see [Symmetry](#symmetry)), native reads each step on the concrete successor of the stored state. See [semantics](semantics.md#steps-in-temporal-properties). |
| TLC | Checked. |
| Z3 | Checked in its bounded lasso search. |
| Apalache | Every temporal property is `NotChecked`. |

A temporal property that is a tautology, such as
`all id in set.empty() { eventually { ready } }`, holds in every behavior.
Native, TLC, and Z3 report `Holds` ("always true: holds whatever the model does,
so it checks nothing"), with JSON `reason` `"tautology"`. The exceptions are in
[Tautologies](semantics.md#tautologies).

### Spec clauses, constraints, and views

A spec contains one clause per line. This example shows every clause, but a real
spec cannot have both `view` and `symmetric` (see below):

```talia fragment
spec fair_run {
  constraint counters_bounded # do not expand a state where this derived is False
  action constraint pending_count' <= 100 # do not expand past a failing step
  view public_state # states with equal public_state count as one
  check safety, progress # check only these properties
  symmetric workers # members of workers are interchangeable
  fair worker_progress # weak fairness
  strong fair deliver on (queue, acknowledgements) # strong fairness, narrowed frame
  allow Deadlock # a deadlock is not an error
  expect Holds for safety, progress # the expected outcomes
  run small, large # the scenarios to run
}
```

- **`constraint name`:** Names a Boolean `derived` value. A state where it is
  false is still checked against selected properties, but it is not expanded:
  its successors are not explored.
  Temporal properties can leave out such a state (see
  [Spec constraints and views](semantics.md#spec-constraints-and-views)).
  Several constraints may be listed and all must hold.
- **`action constraint expression`:** Judges a transition and may read primed
  state and primed derived values. As in TLC's `ACTION_CONSTRAINT`, a failing
  transition is still taken so its target state is checked against selected
  properties, but that target state is not expanded (its successors are not
  explored) and is not a deadlock.
- A spec can name one `derived` expression with `view name`. The search treats states with equal
  values of that expression as a single state.
  - `view` cannot be combined with `symmetric`. The result would depend on
    which symmetry representative discovery picks first, so the states and
    their numbering would depend on the search order.
  - A view must read state (a constant derived value is a located error,
    matching TLC, because every state would collapse into one).
- **Instance paths:** `constraint` and `view` names accept the same dotted
  instance paths as reads, including derived values of ordinary, mapped, nested,
  and indexed instances.
- A spec checks every property by default. Use `check p, q` to narrow the selection. Talia combines
  all `check` clauses into one list, accepts dotted instance paths and rejects unknown or repeated
  names.
  - Every `expect ... for` target must appear in the `check` list. Otherwise
    the target is a located error because its expectation would have no
    effect.
  - CLI `--property` cannot add a property excluded by `check` (selecting only
    an excluded property is invalid).

### Fairness clauses

Use `fair action` for weak fairness and `strong fair action` for strong fairness. For an action
or branch without parameters, the clause applies to the whole action or branch.
[Fairness](../learn/fairness.mdx) explains how to choose between the two and interpret a
liveness report.

For a parameterized action, decide whether the promise applies to each instance
or just one. Dependency reports and `talia serve` hovers show the scope of each clause.

| Clause | Scope | Report or hover text |
| --- | --- | --- |
| `fair serve` | Each instance from the `choose` domains in `step` | "fair to each id separately" or "fair to each (id, k) separately" |
| `fair serve(0)` | Only the named instance | "fair to this one instance only" |
| Fairness on an action or branch without parameters | The whole action or branch | "fair to the action as a whole" or "the branch" |

A `choose` domain that reads state causes a compile error. Choose from a
constant set or name each instance with constant arguments. All engines reject a bare
`fair t` if the path to `t` passes through a pattern that can fail to match.
The error names the pattern and suggests `fair t(args)`.

Narrow the frame with `on (x, y)` to count only changes to specific variables
the action writes. Here a delivery counts only if it changes the queue or
the acknowledgements.

```talia fragment
spec main {
  strong fair deliver on (queue, acknowledgements)
}
```

### Scenarios, expectations, and `allow` clauses

A spec without `run` runs every scenario. Each `(spec, scenario)` pair is one
search, with one job per property and one structural job, which is the
generated `types and ranges` job. A property with no
`expect` clause uses its default outcome: `Holds` for invariants, assertions,
and temporal properties, and `Witness` for reachability.

| Property | Allowed `expect` outcomes | Default |
| --- | --- | --- |
| `invariant` | `Holds`, `Counterexample`, `Deadlock` | `Holds` |
| `temporal` | `Holds`, `Counterexample`, `Deadlock` | `Holds` |
| `assert` | `Holds`, `Counterexample`, `Deadlock` | `Holds` |
| `reach` | `Witness`, `Unreachable` | `Witness` |

Actual outcomes also include `Timeout`, `ToolError`, `NotChecked`, `NotRun`, and
the bounded outcomes, but a spec cannot expect these.

| Clause | Effect |
| --- | --- |
| `allow Deadlock` | Disables deadlock checking for the spec's jobs. |
| `allow Stuttering` | Marks a liveness counterexample that ends in stuttering as intended (the result stays `Counterexample`, with no diagnosis printed). |

If any job of a spec and scenario has `expect Deadlock`, the generated
structural job also expects `Deadlock`. An unknown name in `run`, `check`,
`constraint`, `view`, or `expect ... for` is an error.

### Symmetry

Use `symmetric acceptors, values` when the members of each set are interchangeable. For example,
swapping acceptors `A1` and `A2` preserves the behavior, so Talia can check fewer states without
changing the answer. [Scale up a model](../learn/scale-up-a-model.mdx#symmetry) shows the
reduction on a working model.

Each name must be a `const` or `param` set of fieldless constructors from one enum. The sets
must be disjoint. Constructors outside them, such as a `NoValue` sentinel, stay fixed.

The symmetry group is the product of the permutations of each set. A set with zero or one member
adds no permutations. Talia rejects groups larger than 5,040 permutations because the cost of
exact canonicalization per state scales with both group size and state size.

```talia fragment
type Acceptor {
  A1
  A2
  A3
}

type Value {
  V1
  V2
  NoValue # stays fixed when left out of `values`
}

param acceptors: Set(Acceptor)
param values: Set(Value)
state chosen[acceptors]: Value # NoValue until the acceptor accepts

action accept(a: Acceptor) {
  require chosen[a] == NoValue # a fixed constructor may be named
  choose v in values { next { chosen'[a] = v } } # V1 and V2 are never named
}

spec main {
  symmetric acceptors, values # with 3 acceptors and 2 values: group size 3! * 2! = 12
}
```

The compiler rejects uses that break symmetry.

**Allowed:**

- naming a fixed constructor outside the symmetric sets, such as `NoValue`;
- naming a member constructor in the symmetric set itself;
- naming a member constructor in a constant whose evaluated value is unchanged
  by the set's transposition and full-cycle generators. This permits values
  such as the complete set of Paxos majority quorums.

**Not allowed:**

- naming a member constructor directly in model behavior or a checked property;
- using an operation that depends on value order when the operand's type contains
  a symmetric enum, even through a function parameter. A permutation can change
  that order.

| Collection | Operations that depend on order |
| --- | --- |
| Set | `pick`, `set.min`, `set.max`, `set.to_list` |
| List | `list.min`, `list.max` |
| Either | `min` or `max` on the collection |

The operation of `functions.fold_set` must be commutative, and the compiler
cannot check that.

```talia fragment
action favour_a1 {
  require chosen[A1] == V1 # error: names A1 and V1, which symmetric acceptors, values permute
  next {}
}
```

```text
symmetric acceptors: A1 is named here, and a permutation of acceptors changes this expression
  help: remove A1 from this expression, or remove acceptors from symmetric in spec main
```

**What you get.** Native and TLC safety jobs check one canonical representative
per orbit (a group of equivalent states that a permutation maps onto each
other). The safety jobs are state invariants, step invariants, action
assertions, reachability, and deadlock detection. Their distinct-state count is
therefore an orbit count, and reports include the exact group size.

**Which jobs are reduced:**

| Engine / property | Reduced? | Report line |
| --- | --- | --- |
| Native and TLC safety jobs | yes | the exact group size |
| Native temporal jobs and refinement-fairness jobs | yes | `symmetry: Emerson and Sistla annotated quotient (group size N, M orbits)` |
| TLC temporal jobs | no | |
| Apalache and Z3 temporal jobs | no | `symmetry not applied: engine` |
| Native: a property with existential, nested, mixed, or several symmetric indices | no | `symmetry not applied: the property quantifies over <set> other than with one outer all (group size N)` |
| Native: fairness with several varying symmetric arguments, a Cartesian index, or a symmetric value that is not passed as one direct action argument | no | `symmetry not applied: fair <action> is not indexed by one symmetric parameter (group size N)` |

If several sets or actions prevent reduction, the report names the first in source order using the
spelling from the spec.

**How the temporal reduction works.** Liveness checks need extra bookkeeping so
a loop found on the reduced graph is a real loop. Talia records, on each reduced
step, which permutation leads back to the real state, and replays a reported
loop on the real states. Refinement-fairness jobs use the same reduction. See
[engine lowering notes](semantics.md#engine-lowering-and-implementation-notes)
for the Emerson and Sistla quotient details.

Symmetry validation includes every selected mapped-state expression and the
selected abstract spec's fairness arguments after instance parameters and the
refinement mapping have been substituted.

## Operators and precedence

From weakest to strongest:

| Level | Operators | Associativity | Operand/result notes |
| --- | --- | --- | --- |
| 1 | `<=>` | left | Boolean equivalence. |
| 2 | `=>` | none | Boolean implications cannot be chained. Write either `p => (q => r)` or `(p => q) => r`. |
| 3 | `\|\|` | left | Boolean disjunction. |
| 4 | `&&` | left | Boolean conjunction. |
| 5 | `==`, `!=`, `<`, `>`, `<=`, `>=`, `in`, `notin`, `subseteq` | none | Comparisons cannot be chained. |
| 6 | `??` | right | Option fallback. |
| 7 | `..` | left | Inclusive integer range. |
| 8 | `+`, `-`, `union` | left | Number/list addition, subtraction/set difference, and set union. |
| 9 | `*`, `//`, `%`, `intersect` | left | Multiplication, floor division, modulo, and set intersection. |
| 10 | `!`, `-` | prefix | Boolean negation and numeric negation. Prefix `-` is weaker than power: `-2 ^ 2` is `-(2 ^ 2)`. |
| 11 | `^` | right | Integer power: `2 ^ 3 ^ 2` is `2 ^ (3 ^ 2)`. |
| 12 | `f(args)`, `x[key]`, `x.name` | postfix | Calls and access. |

Mixed set operators require explicit grouping even where the table would
otherwise determine precedence. Mixing `??` with levels 1–5 is an ambiguity
error. Mixing `??` with levels 7–11 gives a warning, and `talia fmt` inserts the grouping.
