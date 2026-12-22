# Standard libraries

Talia ships libraries for maps and folds, bags, bit operations, exact rationals, graphs,
relations and bounded FIFO channels. If you know the TLA+ name of an operation, the
[operator tables](#tla-community-operator-names) give its Talia equivalent.

Import a module with `use talia:name` and call its functions as `name.function(...)`. To use
names without the prefix, add a `{ ... }` list or `*` to the import. Only `pub` names are
available under the
[module visibility rules](modules-and-refinement.md#modules-imports-and-visibility).

[Built-in functions](builtins.md) need no import. In particular, the prelude already supplies
[`Option` and its functions](builtins.md#options), so `use talia:option` produces the error
"Talia includes talia:option in the prelude; remove this use declaration".

The library tables use the [same columns](builtins.md#how-to-read-the-tables) as the built-in
tables.

Some library functions have a `requires` clause, which every engine checks at
every call. If the arguments fail the `requires` condition, the engine reports `ToolError` with
`call to '<function>' violates requires`, for example `call to 'bits.and' violates requires`.
See [runtime checks](semantics.md#contract).

## talia:functions

Use `talia:functions` to sum values, invert maps and fold collections into a single result.

```talia fragment
use talia:functions

fn add(total: Int, value: Int) -> Int { total + value }

const votes = {1: 10, 2: 10, 3: 30}
const values = functions.range(votes) # {10, 30}
const unique = functions.is_injective(votes) # False: 10 appears twice
const partial = functions.sum_on(votes, {1, 3}) # 40
const total = functions.fold_set({1, 2, 3}, add, 0) # 6
const listed = functions.to_list({0: "a", 1: "b"}, 2) # ["a", "b"]
```

Native, TLC and Z3 visit elements in `pick` order for set and map folds. Apalache leaves the
order unspecified, so `op` must be commutative and associative.

If changing the input order can change the result, convert the set with `set.to_list` and use
`fold_list`. Every engine traverses that list from first to last.

```talia fragment
use talia:functions

fn append_digit(total: Int, value: Int) -> Int { total * 10 + value }

const twelve = functions.fold_list([1, 2], append_digit, 0) # 12
const twenty_one = functions.fold_list([2, 1], append_digit, 0) # 21
```

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `functions.range(f)` | `Map(k, v) -> Set(v)` | The set of values. | No |
| `functions.is_injective(f)` | `Map(k, v) -> Bool` | `True` when no two keys have the same value. | No |
| `functions.inverse(f)` | `Map(k, v) -> Map(v, k)` | Maps each value back to its key. When `f` is not injective, each value maps to the first matching key in `pick` order (for example, `functions.inverse({1: "a", 2: "a"})` is `{"a": 1}`), matching [deterministic `pick`](language.md#picking-one-element) and [builtins](builtins.md). | No |
| `functions.sum(f)` | `Map(k, Int) -> Int` | The sum of all values. | No |
| `functions.sum_on(f, keys)` | `Map(k, Int), Set(k) -> Int` | The sum of the values at `keys`. The same as `map.sum_on`. | Yes: `map lookup key is absent` |
| `functions.to_list(f, len)` | `Map(Int, a), Int -> List(a)` | `[f[0], ..., f[len - 1]]`. Requires `len >= 0` and keys `0..len - 1`. | Yes: `call to 'functions.to_list' violates requires` (when `len` is negative or a key of `0..len - 1` is missing) |
| `functions.fold_set(values, op, base)` | `Set(v), fn(a, v) -> a, a -> a` | Applies `op` to `base` and each element. `op` must be commutative and associative. | No |
| `functions.fold_function(f, op, base)` | `Map(k, v), fn(a, v) -> a, a -> a` | Applies `op` to `base` and each value. `op` must be commutative and associative. | No |
| `functions.fold_function_on(f, keys, op, base)` | `Map(k, v), Set(k), fn(a, v) -> a, a -> a` | Applies `op` to `base` and the value at each key in `keys`. `op` must be commutative and associative. | Yes: `map lookup key is absent` |
| `functions.sum_by(values, project)` | `Set(v), fn(v) -> Int -> Int` | The sum of `project(x)` for each element `x`. | No |
| `functions.fold_list(values, op, base)` | `List(v), fn(a, v) -> a, a -> a` | Applies `op` to `base` and each element, from first to last. | No |

## talia:bags

A bag keeps a count for each distinct element. Talia represents it as a `Map(a, Int)`.

```talia fragment
use talia:bags

const two_a = bags.add(bags.from_set({"a"}), "a") # {"a": 2}
const with_b = bags.add(two_a, "b") # {"a": 2, "b": 1}
const without_b = bags.remove(with_b, "b") # {"a": 2}: the key goes at count 0
const left_over = bags.diff(with_b, {"a": 1, "b": 3}) # {"a": 1}
const weight = bags.sum({3: 2}) # 6: element 3, two copies
```

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `bags.empty()` | `-> Map(a, Int)` | The empty bag. | No |
| `bags.from_set(values)` | `Set(a) -> Map(a, Int)` | Each element once. | No |
| `bags.to_set(bag)` | `Map(a, Int) -> Set(a)` | The elements, without counts. | No |
| `bags.add(bag, x)` | `Map(a, Int), a -> Map(a, Int)` | Adds one copy of `x`. | No |
| `bags.remove(bag, x)` | `Map(a, Int), a -> Map(a, Int)` | Removes one copy of `x`. The bag drops the key when its count reaches 0. A bag without `x` does not change. | No |
| `bags.diff(left, right)` | `Map(a, Int), Map(a, Int) -> Map(a, Int)` | Each count in `left` minus the count in `right`. Only positive counts stay. | No |
| `bags.sum(bag)` | `Map(Int, Int) -> Int` | The sum of each element times its count. | No |
| `bags.image(bag, project)` | `Map(a, Int), fn(a) -> b -> Map(b, Int)` | The bag of `project(x)`. Counts of elements with the same image are added. | No |

## talia:bits

Bitwise operations on non-negative integers.

```talia fragment
use talia:bits

const both = bits.and(12, 10) # 8: 0b1100 and 0b1010
const either = bits.xor(12, 10) # 6
# bits.and(-1, 3) fails: "call to 'bits.and' violates requires"
```

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `bits.and(a, b)` | `Int, Int -> Int` | Bitwise and. Requires `a >= 0` and `b >= 0`. | Yes: `call to 'bits.and' violates requires` |
| `bits.xor(a, b)` | `Int, Int -> Int` | Bitwise exclusive or. Requires `a >= 0` and `b >= 0`. | Yes: `call to 'bits.xor' violates requires` |

## talia:dyadic

Use dyadic rationals to compute exact averages without floating point.

```talia fragment
use talia:dyadic { Rational }

const half = dyadic.half(dyadic.one()) # Rational(num: 1, den: 2)
const three_quarters = dyadic.add(half, dyadic.half(half)) # Rational(num: 3, den: 4)
const whole = dyadic.sum({1: half, 2: Rational(num: 1, den: 2)}) # Rational(num: 1, den: 1)
```

A dyadic rational is a fraction whose denominator is a power of two. The library
declares `type Rational { Rational(num: Int, den: Int) }`. To build a value
directly, import the type name: `use talia:dyadic { Rational }`.

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `dyadic.zero()` | `-> Rational` | `Rational(num: 0, den: 1)`. | No |
| `dyadic.one()` | `-> Rational` | `Rational(num: 1, den: 1)`. | No |
| `dyadic.is_dyadic(x)` | `Rational -> Bool` | `True` when `x.den` is a positive power of two. | No |
| `dyadic.add(x, y)` | `Rational, Rational -> Rational` | The sum, reduced by common powers of two. Requires both arguments to be dyadic. | Yes: `call to 'dyadic.add' violates requires` |
| `dyadic.half(x)` | `Rational -> Rational` | `x / 2`, reduced. Requires `x` to be dyadic. | Yes: `call to 'dyadic.half' violates requires` |
| `dyadic.sum(values)` | `Map(k, Rational) -> Rational` | The sum of all values. Requires every value to be dyadic. | Yes: `call to 'dyadic.sum' violates requires` |

## talia:graphs

Use `talia:graphs` to test reachability, trees and cycles. In a tree, edges point from child to
parent.

<!-- figure:GraphTreeDirectionFigure -->

```talia fragment
use talia:graphs

const edges = {(1, 2), (2, 3)}
const from_one = graphs.reachable(edges, {1}) # {1, 2, 3}
const next_of_one = graphs.successors(edges, 1) # {2}
# a tree's edges point from child to parent:
const tree = graphs.is_tree_with_root({1, 2, 3}, {(2, 1), (3, 1)}, 1) # True
const upside_down = graphs.is_tree_with_root({1, 2, 3}, {(1, 2), (1, 3)}, 1) # False
```

A directed graph is a node set `Set(n)` and an edge set `Set((n, n))`. An
undirected graph uses edges `Set(Set(n))`, where each edge has one or two
nodes. Nodes and edges are separate arguments.

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `graphs.transpose(edges)` | `Set((n, n)) -> Set((n, n))` | Every edge reversed. | No |
| `graphs.is_directed_graph(nodes, edges)` | `Set(n), Set((n, n)) -> Bool` | `True` when every edge joins two nodes in `nodes`. | No |
| `graphs.successors(edges, node)` | `Set((n, n)), n -> Set(n)` | The targets of the edges from `node`. | No |
| `graphs.reachable(edges, starts)` | `Set((n, n)), Set(n) -> Set(n)` | Every node reachable from `starts`, including `starts`. For the nodes reachable in one step or more, use `graphs.reachable(edges, starts) - starts`. | No |
| `graphs.are_connected(edges, from, to)` | `Set((n, n)), n, n -> Bool` | `True` when `to` is reachable from `from`. | No |
| `graphs.is_tree_with_root(nodes, edges, root)` | `Set(n), Set((n, n)), n -> Bool` | `True` when the edges point from child to parent and form a tree with root `root` over all of `nodes`. | No |
| `graphs.is_undirected_graph(nodes, edges)` | `Set(n), Set(Set(n)) -> Bool` | `True` when each edge is a set of one or two nodes in `nodes`. | No |
| `graphs.is_connected(nodes, edges)` | `Set(n), Set(Set(n)) -> Bool` | `True` when one node reaches every node of `nodes` through the undirected edges. An empty node set gives `False`. | No |
| `graphs.is_simple_cycle(nodes, successor)` | `Set(n), Map(n, n) -> Bool` | `True` when `successor` makes one cycle through every node. Requires `successor.keys == nodes` and every successor in `nodes`. | Yes: `map lookup key is absent` when a node has no successor. Other cases are not reported |

## talia:relation

Order checks on a relation, which is the set of pairs for which it holds.

```talia fragment
use talia:relation

const less = {(1, 2), (2, 3), (1, 3)}
const total = relation.is_strict_total_order(less, {1, 2, 3}) # True
```

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `relation.is_strict_total_order(r, values)` | `Set((a, a)), Set(a) -> Bool` | `True` when `r` is irreflexive, transitive, and total on `values` (see below). | No |

In the example, the relation orders the numbers 1, 2 and 3.

```text
1 ─────▶ 2 ─────▶ 3
│                 ▲
└─────────────────┘
```

- **Irreflexive** means no element relates to itself.
- **Transitive** means that whenever two pairs connect through a shared middle
  element, the relation also contains the direct pair. Here `(1, 2)` and `(2, 3)`
  require `(1, 3)`.
- **Total** means the relation orders every two distinct elements of `values`
  in one direction or the other.

## talia:channel

Each `talia:channel` instance maintains a bounded FIFO queue.

```talia fragment
use talia:channel

type Request { Get }

inst requests = channel(msg = Request, cap = 3) # its own buffer: List(Request)

action ask { requests.send(Get) } # enabled while fewer than 3 are queued
action serve { requests.receive } # removes the first; enabled when not empty
invariant bounded { requests.buffer.size <= 3 }
```

`talia:channel` is a stateful module, so a model uses it only through an
instance, such as `inst requests = channel(msg = Request, cap = 3)`. See
[modules, imports, and visibility](modules-and-refinement.md#modules-imports-and-visibility).

| Member | Kind | What it does |
| --- | --- | --- |
| `msg` | `param msg: Type` | The message type. |
| `cap` | `param cap: Int` | The capacity. |
| `buffer` | `pub state buffer: List(msg)` | The queued messages. It starts as `[]`. |
| `send(message)` | `pub action` | Appends `message`. Enabled when `buffer.size < cap`. |
| `receive()` | `pub action` | Removes the first message. Enabled when `buffer.size > 0`. |

## TLA+ community operator names

The tables below translate TLA+ community operators into Talia's snake_case names, grouped by
library. For diagnostics, the compiler reads only identifiers with implementations from
[`libraries/community-operators.json`](../../libraries/community-operators.json). The tables
also include symbolic operators and compound expressions, which the compiler cannot mistake for
unknown identifiers.

### talia:functions

| TLA+ name or form | Talia name |
| --- | --- |
| `Range(f)` | `functions.range(f)` |
| `IsInjective(f)` | `functions.is_injective(f)` |
| `AntiFunction(f)` | `functions.inverse(f)` |
| `SumFunction(f)` | `functions.sum(f)` |
| `SumFunctionOnSet(f, keys)` | `functions.sum_on(f, keys)` |
| `FunAsSeq(f, len, cap)` | `functions.to_list(f, len)` (result and input keys are zero-based) |
| `FoldSet(values, op, base)` | `functions.fold_set(values, op, base)` |
| `FoldFunctionOnSet(op, base, f, keys)` | `functions.fold_function_on(f, keys, op, base)` |
| `FoldFunction(op, base, f)` | `functions.fold_function(f, op, base)` |
| `MapThenFoldSet` when `op` is `+` (a sum of integer projections) | `functions.sum_by(values, project)` |
| list left fold | `functions.fold_list(values, op, base)` |

### talia:bits

| TLA+ name or form | Talia name |
| --- | --- |
| `left & right` | `bits.and(left, right)` |
| `left ^^ right` | `bits.xor(left, right)` |

### talia:bags

| TLA+ name or form | Talia name |
| --- | --- |
| `EmptyBag` | `bags.empty()` |
| `SetToBag(values)` | `bags.from_set(values)` |
| `BagToSet(bag)` | `bags.to_set(bag)` |
| `BagAdd(bag, value)` | `bags.add(bag, value)` |
| `BagRemove(bag, value)` | `bags.remove(bag, value)` |
| `left (-) right` | `bags.diff(left, right)` |
| `SumBag(bag)` | `bags.sum(bag)` |
| `BagOfAll(project, bag)` | `bags.image(bag, project)` |

### talia:dyadic

| TLA+ name or form | Talia name |
| --- | --- |
| `Zero` | `dyadic.zero()` |
| `One` | `dyadic.one()` |
| `Add(left, right)` | `dyadic.add(left, right)` |
| `Half(value)` | `dyadic.half(value)` |
| `IsDyadicRational(value)` | `dyadic.is_dyadic(value)` |
| `FoldFunction(Add, Zero, values)` | `dyadic.sum(values)` |

### talia:graphs

| TLA+ name or form | Talia name |
| --- | --- |
| `Transpose(graph)` | `graphs.transpose(edges)` |
| `IsDirectedGraph(graph)` | `graphs.is_directed_graph(nodes, edges)` |
| `Successors(graph, node)` | `graphs.successors(edges, node)` |
| `Children(graph, node)` | `graphs.successors(edges, node)` |
| `ReachableFrom(starts)` | `graphs.reachable(edges, starts)` |
| `Descendants(graph, starts)` | `graphs.reachable(edges, starts) - starts` |
| `AreConnectedIn(from, to, graph)` | `graphs.are_connected(edges, from, to)` |
| `IsTreeWithRoot(graph, root)` | `graphs.is_tree_with_root(nodes, edges, root)` |
| `IsUndirectedGraph(graph)` | `graphs.is_undirected_graph(nodes, edges)` |
| `IsStronglyConnected(graph)` | `graphs.is_connected(nodes, edges)` |
| `IsSimpleCycle(nodes, next)` | `graphs.is_simple_cycle(nodes, successor)` |

### talia:relation

| TLA+ name or form | Talia name |
| --- | --- |
| `IsStrictlyTotallyOrderedUnder(op, values)` | `relation.is_strict_total_order(relation, values)` (build the set of pairs where `op(a, b)` is true, and pass that set as `relation`) |

### Built-in list and set functions

| TLA+ name or form | Talia name |
| --- | --- |
| `IsPrefix(prefix, list)` | `list.is_prefix(prefix, list)` |
| `IsStrictPrefix(prefix, list)` | `list.is_strict_prefix(prefix, list)` |
| `RemoveAt(list, index)` | `list.remove_at(list, index - 1)` (Talia indices are zero-based) |
| `Remove(list, value)` | `list.remove_all(list, value)` |
| `LongestCommonPrefix(lists)` | `list.longest_common_prefix(lists)` |
| `ToSet(list)` | `list.to_set(list)` |
| `SetToSeqs(values)` | `list.permutations(values)` |
| `SetToSeq(values)` | `set.to_list(values)` (elements are in value order) |
| `Max(values)` | `set.max(values)` |
| `Min(values)` | `set.min(values)` |
| `BoundedSeq(values, n)`, `SeqOf(values, n)` | `list.bounded(values, n)` |
