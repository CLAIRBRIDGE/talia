# Writing a Talia model

Start with [the library](../models/library.tal) for a single file or
[orders](../models/orders.tal) and [its entry file](../models/orders-run.tal)
for a parameterized model. Run the checker on the entry file. The loaded model
needs one `init` and one `step`. Write one declaration, branch or assignment per
line. Use `#` for comments and `//` for floor division.

## Values and declarations

| Form | Use |
| --- | --- |
| `param limit: 1..10` | A scenario supplies a constant in the inclusive range. |
| `const ids = 1..limit` | A fixed set for each scenario. A reversed range is empty. |
| `assume positive { limit > 0 }` | Check the inputs before the search. |
| `state n: 0..10` | Initialize with `n = 0`. The range checks writes, so guard an increment at the upper bound. |
| `state busy[ids]: Bool` | One Boolean per key in `ids`. |
| `derived full = n == limit` | Compute on read. In a step expression `full'` uses the successor state. |
| `fn double(x: Int) -> Int { x * 2 }` | Pure helper. Use `let y = double(n)` in a block and `fn(x) { x * 2 }` as a callback. |

Initialize every key at once with `busy |-> False` in `init`.
Scalars include `Int`, `Bool` (`True`, `False`) and `String` (double quotes).
For `type Phase { Idle }` add each further case on its own line. A record
`type Job { id: Int }` takes `Job(id: 1)`. Read `job.id` and copy with
`Job(..job, id: 2)`. A tuple `(Int, Bool)` has fields `.0` and `.1`.

For messages put constructors such as `Send(id: Int)` and `Ack` on separate
lines inside `type Message { ... }`. Construct `Send(id: 1)` and branch with
`case msg { ... }`, one arm per line, such as `Send(id: k) -> k` and `Ack -> 0`.
Cover every case. Bind all fields or end the pattern with `..`.
`Option(Int)` (also `Int?`) has `Some(1)` and `None`. Give empty collections
and `None` a type through the surrounding declaration.

## Expressions and builtins

Use `==` and `!=` for structural comparisons, `!`, `&&`, `||`, `=>` and `<=>`
for logic, and `if ready { 1 } else { 0 }` for a value. Parenthesize nested
implications and mixed set operators. Integers support `+`, `-`, `*`, `//`,
`%` and `^`. Division and modulo require positive divisors. Powers require
a nonnegative exponent and exclude `0 ^ 0`. Use `int.abs(x)`, `min(x, y)`
and `max(x, y)`.

Use `all i in ids { busy[i] }` or `any i in ids { busy[i] }`. On an empty
domain the former is true and the latter false. Check a witness for a
nonempty domain when a universal claim could pass vacuously.

- `Set(Int)` removes duplicates. Filter with `{i in ids | busy[i]}` and
  transform with `{i + 1 for i in ids}`. Use `set.of(1, 2)`, `set.empty()`,
  `set.range(1, 3)`, `set.insert(s, x)`, `set.remove(s, x)`, `set.union(s, t)`,
  `set.intersect(s, t)`, `set.difference(s, t)` and `set.is_subset(s, t)`.
  Test `x in s` or `set.contains(s, x)`. Check `set.is_empty(s)` before
  `set.pick(s)`, `set.min(s)` or `set.max(s)`. `pick s` selects a fixed
  element. `set.subsets(s)` generates the power set and `set.to_list(s)`
  imposes an order.
- `List(Int)` preserves order and duplicates. Start with `[]` or `[1, 2]`.
  `list.append(q, x)` adds one item and `list.concat(q, r)` joins lists.
  Guard `list.first(q)` and `list.rest(q)` with `!list.is_empty(q)`.
  `q[i]` and `list.remove_at(q, i)` need a valid zero-based index. `q[i:j]`
  excludes `j` and clamps bounds. Use `list.contains(q, x)` before
  `list.index_of(q, x)`. `list.remove_all(q, x)` removes every match.
  `list.to_set(q)` drops multiplicity and `list.bounded(s, n)` generates
  all lists up to length `n` over `s`.
- `Map(Int, Bool)` accepts `{1: True}` or `{i in ids |-> False}`.
  `map.from_keys(ids, fn(i) { i == 1 })` builds one entry per key.
  Test `k in m` before `m[k]`. `map.keys(m)` returns the domain and
  `map.sum_on(m, keys)` requires an integer value for every selected key.
  `map.insert(m, k, v)` adds or replaces a key in a dynamic map. For fixed
  keys write `busy'[k] = True` inside `next`.
- `s.size`, `q.size` and `m.size` abbreviate `set.size(s)`, `list.length(q)`
  and `map.size(m)`. Sets and lists both support `filter` and `map`, for
  example `set.filter(ids, fn(i) { i > 1 })` and `list.map(q, double)`.
  `option.has_value(o)` tests presence, `option.map(o, double)` transforms
  a present value and `option.unwrap_or(o, 0)` means `o ?? 0`.

## Actions and scheduling

Declare `action take(i: Int) { ... }`. In `step`, `choose i in ids { take(i) }`
explores every binding. To offer alternatives put each call on a separate
line inside `choose { ... }`. A constant empty choice is an error. An empty
state-dependent domain disables that path. `choose Send(id) in messages { ... }`
selects matching messages only. Initialization can also use `choose`.

Within an action, `require !busy[i]` disables the path if false. A named
`assert capacity { n < limit }` creates a property job while keeping the path.
For alternatives use `when condition { ... } else { ... }`. Finish with one
atomic transition such as `next { busy'[i] = True }`. Bare names and indices
read the old state, writes happen together and omitted values persist.
Avoid overlapping writes, including a whole map and one of its keys.
`next {}` leaves ordinary state unchanged. `enabled take(i)` tests whether
a path is available.

Declare faults and external inputs with `env action`. They still need a route
from `step`. A process group skips its environment members, so schedule those
separately. Fairness on external inputs assumes cooperation and triggers a warning.

## Processes, modules and refinement

[The worker model](models/process-refines.tal) imports [a counter](models/finished.tal).
`process worker(ids) tracks phase: Phase start Idle { ... }` declares the stages,
the map `phase` and its initial value. Without `start` initialize it yourself.
`action take(self: worker[Idle -> Busy])` guards the old stage and writes the new
one automatically. For `worker[Busy -> {Idle, Done}]` write `phase'[self]`
in the body. `step { worker }` chooses a member and an enabled action.

Resolve imports from the nearest ancestor with `talia.toml` or, without one,
the entry directory. Omit `.tal` and avoid `.` or `..` path segments.
`use finished` loads `finished.tal` with qualified names. `use orders *` brings
names into scope directly. `use actions/advance as ops { advance }` gives the
alias `ops` and also makes `advance` available unqualified. Each file imports
its own dependencies.
`inst inbox = box(msg = Request, cap = 3)` supplies named parameters to a
module declaring `param msg: Type` and `param cap: Int`. A plain instance
owns state. `inst nodes[i in ids] = node(id = i)` creates one per index.

`inst count = finished(limit = 2) maps { done = n }` instead computes every
abstract variable from concrete state. Include `refines count` in the spec
(qualify as `refines count.main` for multiple abstract specs). The initial
projection must satisfy abstract initialization. Each step must match an
abstract step or preserve the projection, and abstract fairness must hold.
Inspect `mapped` on trace steps. Mapping alone skips abstract range checks.
Select mapped properties explicitly with `check` or `expect`. Mapped action
assertions already produce jobs.

## Properties, scenarios and specs

| Declaration | Question |
| --- | --- |
| `invariant safe { n <= limit }` | Does every reachable state satisfy it? |
| `invariant monotone { n' >= n }` | Does each transition preserve it? |
| `reach fills { full }` | Is there a path to a full state? |
| `temporal responds { always { pending => eventually { done } } }` | Does every request get a response on every allowed infinite run? Quantify temporal formulas over constant domains. |

For a step predicate such as `n' > n` or an action call inside a temporal
property, use `always { eventually { ... } }` or `eventually { always { ... } }`
at the top level. For a rule about every transition use a step invariant.

`scenario small { limit = 2 }` supplies every parameter exactly once. Use
literal integers, Booleans, strings, enum cases, sets or records. A parameterized
entry needs a scenario. In `spec main { ... }` put each clause on its own line.

- `run small, large` selects scenarios and `check safe, fills` selects properties.
  Omitting either selects all in that category. Each pair of spec and scenario
  also gets a structural job.
- `fair take` requires progress under continuous enabledness. `strong fair take`
  covers repeated enabledness even with gaps. A group is fair as a whole.
  A bare parameterized action covers each instance inferred from constant
  choice domains. Name `fair take(1)` for one instance or when inference fails.
  `on (n, busy)` counts only steps changing the named frame. Compare with
  an unfair spec before claiming progress.
- `constraint inside` names a Boolean derived value. `action constraint n' <= 5`
  filters steps. Both check the boundary target for safety and stop expanding
  past it. Temporal coverage may shrink.
- `view public_state` merges equal values of one state-dependent derived
  expression. `symmetric workers` merges permutations of interchangeable
  cases. Use only one technique per spec and check the
  [reduction limits](cli-and-limits.md#reductions-and-certificates).
- `allow Deadlock` disables deadlock checks for intentional termination.
  `allow Stuttering` suppresses the stuttering diagnosis while retaining the
  counterexample. Safety, assertions and temporal jobs default to `Holds`.
  Use `expect Counterexample for safe` or `expect Deadlock for safe` for a
  deliberate failure. Reach defaults to `Witness` and also accepts
  `expect Unreachable for fills`. Expectations change which outcomes pass.
