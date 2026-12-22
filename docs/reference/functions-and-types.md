# Types, functions, and recursion

A `type` declaration defines the values a model can represent. Use records for named fields,
message types for alternatives and `Option` for a value that may be absent.

Pure functions compute new values without changing state. They can take type parameters and
other functions as arguments. A recursive call must make progress toward a base case. The
[language reference](language.md) covers the surrounding model declarations, collections,
actions and specs.

## Functions and local bindings

A function returns its final expression. A block may bind values before that
expression:

```talia fragment
fn eligible(values: Set(Int), limit: Int) -> Set(Int) {
  let positive = {value in values | value > 0}
  {value in positive | value <= limit}
}
```

Talia evaluates a `let` binding once. If you write `let i = x` before the step, `phase'[i]` reads
the next `phase` at the old value of `x`. Priming `phase` leaves `i` unchanged.
- Write `let j = x'` when the local value itself should come from the next
  state.
- This differs from a top-level `derived`, which is re-evaluated in the state
  where it is read.

```talia fragment
action mark {
  let i = x # i is x before the step
  next { phase'[i] = Busy } # the next phase, at the old x
}

invariant stays_busy {
  let j = x' # j is x after the step
  phase[j] == Busy => phase'[j] == Busy # phase[j]: the old phase, at the new x
}
```

### Generic functions

A generic function can work with different types in the same model. In a function
signature, a lowercase name such as `a` stands for a type. Talia infers it from the
arguments at each call.

```talia fragment
fn identity(value: a) -> a { value }

const three = identity(3)  # returns Int
const text = identity("x") # returns String
```

#### Inferring the result type

A map has two type variables here, one for its keys and one for its values.
Only the value type determines the result.

```talia fragment
fn values_of(values: Map(k, v)) -> Set(v) {
  {values[key] for key in map.keys(values)}
}

const scores = values_of({"a": 1, "b": 2}) # {1, 2}
```

The scores are integers, so the result is a set of integers. Every type variable
in the return type must appear in at least one parameter.

#### Requiring the same type

Repeat a type variable to require two arguments to have the same type.

```talia fragment
fn same(left: k, right: k) -> k { left }

const ok = same(1, 2)
# const bad = same(1, "x")
```

Uncomment the last line to see which arguments disagree.

```text
type variable k is Int from argument 1 but String from argument 2
```

#### Where type variables apply

| Context | Rule |
| --- | --- |
| Declarations | Use type variables in function signatures and in the parameters and constructor fields of [generic types](#type-parameters). |
| Collections and tuples | Examples include `Map(k, List(v))` and `(Set(k), List(v))`. |
| Parameterized types | A type argument can itself be a variable, as in `Option(a)`. |
| Recursion | Each top-level call infers types afresh. Recursive calls keep those types. |
| Other declarations | Lowercase names do not make actions, callbacks, state, model parameters or scenarios generic. |

For implementation details, see the [engine lowering notes](semantics.md#engine-lowering-and-implementation-notes).

### Higher-order functions

A declared function parameter may have a function type. Write its argument
types between `fn(` and `)`, followed by its result type:

```talia fragment
fn fold(values: Map(k, v), op: fn(a, v) -> a, base: a) -> a {
  fold_function_on(values, map.keys(values), op, base)
}

const named_total = fold(balance, add, 0)
const inline_total = fold(balance, fn(total, value) { total + value }, 0)
```

A call may pass either a named `fn` or the same lambda syntax used by `all`,
`any`, `map.from_keys`, `set.filter`, and `set.map`. Function types participate
in generic unification, so the callback's argument and result types must fit the
declared parameter type. A function parameter can be forwarded to another
higher-order function. A lambda uses the bindings in scope where you define it.

Function values are operators, not data. They cannot be written to state,
placed in a set or map, or compared with `==` or `!=`:

```talia fragment
# state f: fn(Int) -> Int # error: function values cannot be stored in state
```

If an inner lambda reads a name bound by an outer lambda, Z3 reports
`value has no symbolic binding`. The
[engine lowering notes](semantics.md#engine-lowering-and-implementation-notes) explain how each
engine handles function arguments.

### Recursion

A function can call itself directly if every recursive call shrinks toward a base case. Model
checkers cannot follow arbitrary call cycles or unbounded loops, and Z3 and Apalache need a finite
formula before they can solve the model.

<!-- figure:RecursionRulesFigure -->

#### What is rejected

- **Mutual recursion:** a function may call itself directly, never through
  another function:

  ```talia skip=compile-error
  fn is_even(n: Int) -> Bool {
    if n == 0 { True } else { is_odd(n - 1) } # error: mutual recursion is unsupported; only direct self-recursion is supported
  }
  fn is_odd(n: Int) -> Bool {
    if n == 0 { False } else { is_even(n - 1) }
  }
  ```

- **Unrecognized shrinks without `decreases`:** even if a function terminates,
  Talia rejects it unless the self-call matches one of the three built-in
  shrinking forms below or carries a `decreases` clause:

  ```talia skip=compile-error
  fn halvings(n: Int) -> Int {
    if n <= 1 { 0 } else { 1 + halvings(n // 2) } # error: recursive call to `halvings` must shrink a parameter ... add `decreases <int expr>` for other recursion
  }
  ```

- **Depth over 2,048 at runtime:** native evaluation runs on scoped threads
  with a fixed 128 MiB stack and stops at 2,048 nested recursive calls with a
  located error instead of overflowing the stack.

#### Form 1: automatic shrinking (no `decreases` needed)

When every self-call shrinks at least one parameter in one of these three forms,
you do not need a `decreases` clause:

| Argument form | Example | Runtime check on each self-call |
| --- | --- | --- |
| `p - k`, where `k` is a positive integer literal | `sum_to(n - 1)` | `n - 1` must be nonnegative and smaller than `n` |
| `list.rest(p)` | `count_items(list.rest(xs))` | the list must be shorter |
| `p - {x}`, where `x` comes from `p` via `pick` or a binder in the same function | `sum_set(s - {x})` | the set must have fewer elements |

```talia fragment
fn sum_to(n: Int) -> Int {
  if n <= 0 { 0 } else { n + sum_to(n - 1) }
}

fn count_items(xs: List(Int)) -> Int {
  if xs == [] { 0 } else { 1 + count_items(list.rest(xs)) }
}

fn sum_set(s: Set(Int)) -> Int {
  if s == set.empty() {
    0
  } else {
    let x = pick s
    x + sum_set(s - {x})
  }
}
```

#### Form 2: general recursion with `decreases` (and optional `requires`)

For any other shrinking recursion (such as `n // 2` or growing a set toward a
finite universe), add a `decreases` clause after the signature. If you also
need a precondition, put `requires` directly before `decreases`, one indented
line each:

```talia fragment
fn halvings(n: Int) -> Int
  requires n >= 0 # checked on every call
  decreases n     # integer measure: must stay >= 0 and strictly shrink
{
  if n <= 1 { 0 } else { 1 + halvings(n // 2) }
}

# every value of universe that current reaches by steps of + 1
fn close(current: Set(Int), universe: Set(Int)) -> Set(Int)
  requires current subseteq universe
  decreases set.size(universe - current)
{
  let grown = current union {x + 1 for x in current | x + 1 in universe}
  if grown == current { current } else { close(grown, universe) }
}

const halves = halvings(8) # 3
const reached = close({0}, 0..3) # {0, 1, 2, 3}
const partial = close({2}, {0, 2, 3}) # {2, 3}
```

Talia checks the contract at runtime on the calls the model actually reaches.

- On every self-call, `decreases measure` must produce a nonnegative `Int` (`>= 0`) strictly
  smaller than the caller's measure.
- Every engine checks `requires condition` against the arguments of each call, including
  collection callbacks. A failed self-call reports
  `recursive call to '<function>' violates requires`. Other calls report
  `call to '<function>' violates requires`.

Native and TLC diagnostics point to the recursive call. Passing these checks gives no
termination guarantee for inputs outside the checked scenarios.

#### Engine restrictions on recursion

Z3 and Apalache expand a directly recursive function into a finite number of calls.
The model must supply enough information to determine how many calls are possible.

| What shrinks | How to find the bound |
| --- | --- |
| Set | Count the possible values of the element type. |
| List | Use the [maximum length](semantics.md#lists-on-the-symbolic-engines) implied by the model and step bound. |
| Integer or `decreases` measure | Find the largest starting value allowed by a range, constant, scenario or call site. |

If the bound is missing, the engine names the function and the information it needs at
the declaration. There is no command-line override.

Z3 also checks whether a run can exhaust the bound. Apalache emits one operator body
for each possible decrease plus the base case. A valid call cannot reach the final
expression, which Apalache keeps as a marker with a source location.

If the required depth exceeds [Apalache's heap budget](known-limits.md#apalache),
Talia rejects the model. Reduce the starting bound or use `--engine native`.

- **Lean certificate (`--certify-translation`):** any helper function is
  outside the certified scalar fragment and is reported by the normal
  certification coverage diagnostic.
- **Passing another function on a recursive call:** every engine allows a
  recursive call to forward the same function parameter it received. Only
  `--engine native` checks a recursive call that passes a *different* function:

```talia fragment
fn double(x: Int) -> Int { x * 2 }
fn apply_n(f: fn(Int) -> Int, n: 0..3, x: Int) -> Int {
  if n == 0 { x } else { apply_n(double, n - 1, f(x)) } # passes double, not the f it received
}
```

| Engine | A recursive call that passes another function |
| --- | --- |
| native | Checked. |
| TLC | Tool error (message 1 below). |
| Z3 | Refused (message 2 below). |
| Apalache | Refused. |

```text
1. TLC cannot check this model: the recursive call of 'NAME' at FILE:LINE passes another function; TLA+ allows only data parameters for a RECURSIVE operator. Use --engine native.
2. not supported on the symbolic engine (Z3) yet: this recursive call of 'NAME' passes a function argument that is not the function parameter it received
```

`talia compile` writes the TLA+ for such a model and prints a warning.

## Message types and case

A message type (tagged union) models values that can take several shapes, such
as network packets or protocol events, and `case` branches on which shape a
value has. A message type may mix constructors with fields and without fields.
A pattern lists every field or ends with `..`, and it can rename a field with
`field: local`. Writing only `field` is shorthand for `field: field`, and fields
may appear in any order.

```talia fragment
type Message {
  Prepare(ballot: Int)
  Promise(ballot: Int, accepted: Int)
  Ack
}

const ballot = 2
const previous = 1
const prepared = Prepare(ballot) # bare ballot means ballot: ballot
const promised = Promise(ballot, accepted: previous)
const messages = {prepared, promised, Ack}

fn ballot_of(message: Message) -> Int {
  case message {
    Prepare(ballot: value)     -> value # renames the field ballot to value
    Promise(ballot: value, ..) -> value # .. skips the other fields
    Ack                        -> 0
  }
}

const latest = ballot_of(promised) # 2
# only Promise values bind; Prepare and Ack are skipped
const has_promise = any Promise(ballot: value, ..) in messages { value > 0 } # True
```

Constructor patterns are accepted anywhere a finite binder is accepted:
`choose`, `all`, `any`, set filters, set images, and maps from keys. Values with
another constructor are skipped. Consequently `all` over no matches is `True`,
`any` is `False`, and filter/image/map comprehensions contain only matches. In a
map-from-keys comprehension the key remains the original matching message, and
the bound fields are in scope only in the value expression.

Tuple patterns are accepted in the same binders and in `case` arms. They may be
nested and may discard positions with `_`: `(from, to)`, `(from, _)`, and
`((from, to), flag)`. The pattern arity must equal the tuple arity.

```talia fragment
const edges = {(1, 2), (2, 3)}
const sources = {from for (from, _) in edges} # {1, 2}

state at: 1..3

action traverse {
  choose (from, to) in edges { # binds both positions of each pair
    require at == from
    next { at' = to }
  }
}
```

A tuple pattern can hold a constructor pattern at any position, also nested:
`(Used(k), j)`. A nested constructor mismatch makes the binder skip the element, just as a mismatch
in the outermost constructor does. In `case`,
one tuple arm must match every value, so a constructor inside it must be the
only constructor of its type. Otherwise the error is `non-exhaustive case;
missing NAME`:

```talia fragment
type Slot {
  Free
  Used(k: Int)
}

fn total(x: (Slot, Int)) -> Int {
  case x {
    (Used(k), j) -> k + j # error: non-exhaustive case; missing Free
  }
}
```

A bare name that starts with a capital letter is a constructor pattern wherever
a pattern goes, and it matches only that constructor and binds no name. A binder
name, by contrast, starts with a lower-case letter:

| You write | Meaning |
| --- | --- |
| `choose Idle in modes { ... }` | takes only `Idle`; binds no name |
| `choose idle in modes { ... }` | takes each element of `modes` and binds it to `idle` |
| `choose N in xs { ... }`, where no constructor `N` is in scope | compile error (below) |

- The constructor must have no fields, so write `Name(..)` for one with fields.
- Inside a tuple pattern, `True` and `False` match that Boolean.
- For a module loaded with `use` or `inst`, Talia resolves names within that module and points to
  the error in its source file.

```text
unknown constructor N in an `all` binder
help: a capitalized name in a pattern matches a constructor; a binder name starts with a lower-case letter: write n
```

Traces display a field-less constructor as `Ack`, without parentheses.

### Type parameters

A record or message type declares lowercase type parameters after its name.
Every parameter must occur in at least one constructor field:

```talia fragment
type Box(a) {
  Box(value: a)
}

state boxed: Box(Int)

type Pair(a, b) {
  Pair(left: a, right: b) # each parameter occurs in a field
}

const entry: Pair(String, Int) = Pair(left: "x", right: 1)
const count = entry.right # 1, an Int
```

An application supplies exactly one argument per parameter, and a lowercase
field type must be listed in the declaration's parameter list. Parameterized types
may appear in state, fixed state maps, function and action parameters, function
results, record fields, tuples, and collection element or key types.

### Option

`Option(a)` (short form `a?`) models a value that may be present (`Some(value)`)
or absent (`None`), replacing sentinel values such as `-1` or `NULL`. It is
defined in the core prelude and needs no `use` line:

```talia fragment
state parent[nodes]: Node?
state nested: Node??

const next_parent = parent[node] ?? node
const incremented = option.map(Some(1), fn(value) { value + 1 })
const present = option.has_value(incremented)
```

`T?` means `Option(T)` in every type position. Repeating the suffix nests it:
`Node??` means `Option(Option(Node))`, and `(Int, Bool)?` is an optional tuple.
Tools use the canonical `Option(T)` spelling in traces, view output, and error
messages even when the source used `T?`.

`o ?? default` means `option.unwrap_or(o, default)`. It associates to the
right, so `a ?? b ?? c` means `a ?? (b ?? c)`. The long helper forms remain
valid without warnings. Equality is ordinary message equality, so both
`o == None` and `o != None` work.

How `??` mixes with other operators:

| You write | Result | Why |
| --- | --- | --- |
| `a ?? b + 1` | warning. `talia fmt` writes `a ?? (b + 1)` | `??` is next to an operator that binds tighter: arithmetic, a set operator, or `..` |
| `o ?? d == root` | error: write `(o ?? d) == root` or `o ?? (d == root)` | next to a comparison or a looser Boolean operator, the reading is ambiguous and compilation stops. `talia fmt` never rewrites an ambiguity |
| `a ?? b ?? c` | accepted | a chain containing only `??` needs no parentheses |

Both a bare `Option` and `Option(Int, Bool)` are errors. `Option` owns the global
constructors `Some` and `None`, so another type cannot declare either name.

The checker infers the payload type by unification. A value inside `Some` supplies
its own type. For `None`, the checker needs a surrounding type.

```talia fragment
const present = Some(1)     # Option(Int)
const missing: Int? = None
```

A typed state, parameter, function result or collection can also supply that context.
Without it, the checker rejects `None`.

Use constructor patterns as you would for ordinary messages. They work in `case`,
`choose`, `all` and `any`, as well as filters, images and maps from keys.
A `case` must still cover every constructor.

A single-field constructor may bind its payload positionally:
`Some(payload) -> payload > 0`. Constructors with several fields keep named
patterns, such as `Pair(left: a, right: b)`, so field reordering cannot change
the binding silently.

Before reading the payload, show that the option has a value. Either of these tests
lets the checker treat the value as present on the right of the operator.

```talia fragment
state best: Int?

invariant positive_if_present {
  best != None => best.value > 0
}

invariant present_and_positive {
  option.has_value(best) && best.value > 0
}
```

The first rule allows an absent value. The second requires a positive value.
You can also read the payload in the `then` branch of an `if` that tests for presence,
or on the right of an OR expression when the left side tests for absence.

```talia fragment
invariant absent_or_positive {
  best == None || best.value > 0
}
```

The test can narrow a name, a field or a map lookup with a stable, unprimed key.
It never narrows a primed read. In an action, the test applies after a successful
`require` on the same path. Without a test, use `??` to supply a default.

```talia fragment
state best: Int?

action raise {
  require best != None # from here on, best.value reads the payload
  require best.value > 0 # without the test above: a compile error
  next { best' = Some(best.value + 1) }
}
```

Without the `require best != None` line, the check stops at `best.value`:

```text
best may be None; test best != None first, or write best ?? default
```

Source diagnostics and traces show the type as the source wrote it, such as
`Option(Node)`. Traces render option values as `Some(N1)` and `None`. Recursive
parameterized types are not supported yet.

### Records

A record is a `type` with one constructor. Write each field once as `field: value`, in any order.
When a variable in scope has the same name as a field, you can omit the label.
Talia matches even the abbreviated fields by name, regardless of position.

```talia fragment
# Assume process, code and readable are in scope.
const full = Reply(process: process, code: code, readable: readable)
const short = Reply(process, code, readable)
const mixed = Reply(readable, process, code: code)
```

If you store a record in state, Talia must be able to infer every field type.
Add annotations if you see this diagnostic.

```text
cannot infer complete record field types for <state>; add field annotations or constrain its model uses
```

When you copy a reply, you can use the same shorthand for any field you replace.

```talia fragment
type Reply {
  Reply(process: Int, code: Code, readable: Bool)
}

type Code {
  Refused
  Replay
}

const refused = Reply(process: 1, code: Refused, readable: False)
const readable = True
# copy refused, replace two fields;
# bare 'readable' means readable: readable
const replayed = Reply(..refused, code: Replay, readable)
const code = replayed.code # Replay
```

- **Copy:** `Constructor(..record, field: value)` copies a record and replaces
  the named fields. Only a type with one constructor supports record copy.
- **Comparison and use:** Records compare structurally and may be state values,
  set elements, map values, or list elements.
- **Field errors:** Unknown, missing, or repeated fields are compile-time
  errors.
- **Scenarios:** A scenario parameter accepts a record literal only when it has
  no copy-update and every field value is a literal.
- **Fields of a message type:** A field may be read directly from a message type
  only when every constructor has that field with the same type and, for a range
  type, the same range. Otherwise use `case`. The diagnostic names the
  constructors that do not supply the same field.

**Recursive record and message types:**

A record or message type may contain itself through a field, directly or through
another type, as `Node(child: Tree)` does here:

```talia fragment
type Tree {
  Leaf
  Node(child: Tree) # Tree contains itself through the field child
}
```

- **Where forbidden:** A `param`, a module parameter, a `const`, a `derived`,
  and an action or update parameter cannot have a type that contains a recursive
  record at any position. Every engine rejects each declaration at its site. A
  `state` of such a type (including a channel instance's `buffer`) reports the
  record-field-types error above. A `fn` may take and return such a value.
- **No value order:** A recursive record has no value order, so `set.min`,
  `set.max`, `set.to_list`, `list.min`, and `list.max` fail at the call.

```talia fragment
fn child_or_self(t: Tree) -> Tree { # accepted: a fn may take and return a recursive record
  case t {
    Leaf        -> t
    Node(child) -> child
  }
}
# param t: Tree # refused: a declared value cannot have a recursive type
```

| Where | Message |
| --- | --- |
| `param t: Tree`, and the other declarations above, on every engine | "the type of <name> contains the record <Type>, which contains itself; a declared value cannot have a recursive type" |
| `set.min` (and the other order functions) on a recursive record | "set.min needs an order on <Type>, which is not defined yet; a record that contains itself has none" |
| Apalache: any model with an expression or `fn` of a recursive type | "the type <Type> contains itself; a recursive type is not supported on the Apalache engine yet" |
| Z3: a type that holds itself directly in a field | checked |
| Z3: a type that reaches itself through a collection, tuple, or another record | "not supported on --engine symbolic yet: recursive collection datatype" |
| Z3: a record with no finite value | "not supported on the symbolic engine (Z3) yet: the record <Type> has no finite value" |
| Z3: a comparison of such values when the type holds a list or map | refused |

To resolve `x.value`, the checker needs the type of `x`. It never guesses the record type from
the field name, so another record with a field named `value` cannot affect the result, even if
it comes from a library.

If the type is still unknown at the field read, the checker defers the read until it has
inferred types for the rest of the model. If inference leaves `x` untyped, the checker reports
`cannot tell the type of x here; give x a type`.

```talia fragment
# fn value_of(e) -> Int { e.value }          # error: cannot tell the type of e here; give e a type
fn value_of(e: Operation(Int, Int)) -> Int { e.value } # accepted: e has a record type
```

For a lambda, the receiving function can supply the missing type. Here `project` determines the
type of `entry`, so the field read needs no annotation.

```talia fragment
type Operation(k, v) {
  Operation(key: k, value: v)
}

fn project(op: fn(v, Operation(k, v)) -> v, operation: Operation(k, v), fallback: v) -> v {
  op(fallback, operation)
}

# `entry` has no type; `project` gives it the type Operation(k, v).
fn latest(operation: Operation(k, v), fallback: v) -> v {
  project(fn(value, entry) { entry.value }, operation, fallback)
}
```
