# Built-in functions

Built-in functions and operators are available without imports. The tables group them by operand
type and list the conditions under which a call can fail. The [language reference](language.md)
covers expression syntax, and the
[runtime error reference](semantics.md#numbers-and-partial-operations) describes how each engine
reports failures.

## How to read the tables

- Lowercase names such as `a` and `k` stand for types, just as they do in a
  [generic function](functions-and-types.md#generic-functions).
- A parameter of type `fn(a) -> Bool` accepts a named function or a lambda
  such as `fn(x) { x > 0 }`.
- The Partial column lists possible runtime errors. "No" means the call always returns a value.
  Only calls evaluated on a reachable path can fail. For example, a false `require` stops the
  path before any later call.
- When a call fails, Talia reports `Talia <file>:<line>:<column>: <message>` and ends the
  scenario. Each job in that scenario reports `ToolError`. See the
  [runtime contract](semantics.md#contract) for engine-specific details.
- Talia [integers](semantics.md#integers) have no fixed width. The native engine reports the
  source location of a value outside its 64-bit range. TLC stops at its 32-bit limit.

### Prefix-free calls

Most calls also have a prefix-free form, in which the type of the first argument
selects the function: `contains(values, x)` is `set.contains` for a set and
`list.contains` for a list. The [prefix-free names](#prefix-free-names) table
lists every such name. A function that you declare with the same name takes
precedence.

These calls have no prefix-free form: `set.of`, `set.empty`, `list.of`,
`list.empty`, `set.pick` (`pick s` is already syntax), and `map.sum_on`.

### Value order

`set.to_list`, `set.max`, `set.min`, `list.max`, `list.min` and the one-argument forms of `min`
and `max` require an ordered element type.

- Integers compare by numeric value, `False` precedes `True` and enum values follow declaration
  order.
- Records and tuples of ordered types compare field by field or position by position.
- Strings, message types, sets, lists and maps have no order for these operations. Using them as
  element types here is a type error.

[Picking one element](language.md#picking-one-element) describes the broader order that `pick`
defines for all values, including strings and messages. Folds in `talia:functions` and
`functions.inverse` use that order too.

```talia fragment
# const top = set.max({"b", "a"}) # compile error: strings have no value order
const first = pick {"b", "a"} # legal: "b", fixed by order of first appearance in the model
```

The commented line reports `set.max needs an order on String, which is not defined yet; numbers, Bool, enums, and records and tuples of them have one`.

## Operators

Precedence and grouping rules are in
[operators and precedence](language.md#operators-and-precedence).

| Operator | Operands | Result | What it does | Partial |
| --- | --- | --- | --- | --- |
| `a + b` | `Int`, `Int` | `Int` | Addition. | No |
| `a + b` | `List(a)`, `List(a)` | `List(a)` | Concatenation. To add one element, write `xs + [x]`. | No |
| `a - b` | `Int`, `Int` | `Int` | Subtraction. | No |
| `a - b` | `Set(a)`, `Set(a)` | `Set(a)` | Set difference. To remove one element, write `s - {x}`. | No |
| `a * b` | `Int`, `Int` | `Int` | Multiplication. | No |
| `a // b` | `Int`, `Int` | `Int` | Floor division: `-7 // 2 == -4`. | Yes: `division requires a positive divisor` when `b <= 0` |
| `a % b` | `Int`, `Int` | `Int` | Modulo, in `0..b - 1`: `-7 % 2 == 1`. | Yes: `modulo requires a positive divisor` when `b <= 0` |
| `a ^ b` | `Int`, `Int` | `Int` | Power, right-associative. | Yes: `power requires a non-negative exponent` when `b < 0`; `0 ^ 0 is undefined` |
| `-a` | `Int` | `Int` | Negation. `-2 ^ 2` is `-(2 ^ 2)`. | No |
| `a..b` | `Int`, `Int` | `Set(Int)` | Inclusive range. Empty when `a > b`. | No |
| `<`, `<=`, `>`, `>=` | `Int`, `Int` | `Bool` | Integer comparison. Other types have no comparison operator. | No |
| `==`, `!=` | two values of one type | `Bool` | Structural equality. Function values cannot be compared. | No |
| `!a` | `Bool` | `Bool` | Negation. | No |
| `&&`, `\|\|`, `=>`, `<=>` | `Bool`, `Bool` | `Bool` | Conjunction, disjunction, implication, equivalence. `=>` cannot be chained. | No |
| `x in c`, `x notin c` | element, `Set(a)` or `List(a)` | `Bool` | Membership. `x notin c` is `!(x in c)`. | No |
| `k in m`, `k notin m` | key, `Map(k, v)` | `Bool` | Key membership. | No |
| `a union b`, `a intersect b` | `Set(a)`, `Set(a)` | `Set(a)` | Union and intersection. Mixed set operators need parentheses: `(a union b) intersect c`. | No |
| `a subseteq b` | `Set(a)`, `Set(a)` | `Bool` | Subset test. | No |
| `o ?? d` | `Option(a)`, `a` | `a` | The value in `Some`, or `d` for `None`. Same as `option.unwrap_or`. | No |
| `pick s` | `Set(a)` | `a` | One fixed element of `s`. See [picking one element](language.md#picking-one-element). | Yes: `pick has no element to choose (empty set)` |
| `enabled A` | action | `Bool` | `True` when action `A` has a path whose guards hold. See [enabledness](language.md#enabledness). | No |
| `m[k]` | `Map(k, v)`, `k` | `v` | Map lookup. | Yes: `map lookup key is absent` |
| `l[i]` | `List(a)`, `Int` | `a` | Zero-based list lookup. | Yes: `list index is out of range` |
| `l[i:j]` | `List(a)`, `Int`, `Int` | `List(a)` | Slices follow Python conventions. You can omit either bound, and Talia clamps both to the list's range. | No |

Talia has no `/` operator, so for division that rounds down, write `a // b`.
Talia has no `\X` operator either, so write a product set as an image, such as
`{(x, y) for x in xs, y in ys}`.

```talia fragment
const xs = {1, 2}
const ys = {3}
const pairs = {(x, y) for x in xs, y in ys} # {(1, 3), (2, 3)}, TLA+ xs \X ys
const rounded = -7 // 2 # -4: floor division
const mixed = ({1, 2} union {3}) intersect {2, 3} # {2, 3}: parentheses are required
```

## Integers

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `min(a, b)` | `Int, Int -> Int` | The smaller integer. | No |
| `max(a, b)` | `Int, Int -> Int` | The larger integer. | No |
| `int.abs(x)`, `abs(x)` | `Int -> Int` | Absolute value. | No |
| `int.div(a, b)`, `div(a, b)` | `Int, Int -> Int` | Floor division, the same as `a // b`. | Yes: `division requires a positive divisor` |
| `int.mod(a, b)`, `mod(a, b)` | `Int, Int -> Int` | Modulo, the same as `a % b`. | Yes: `modulo requires a positive divisor` |
| `int.pow(a, b)`, `pow(a, b)` | `Int, Int -> Int` | Power, the same as `a ^ b`. Apalache and Z3 accept `^` and `int.pow` only when the exponent is constant after parameters and constants are substituted. | Yes: `power requires a non-negative exponent`, or `0 ^ 0 is undefined` |
| `set.range(low, high)`, `range(low, high)` | `Int, Int -> Set(Int)` | Inclusive range, the same as `low..high`. | No |

```talia fragment
const smaller = min(3, 5) # 3: two arguments, the integer form
const smallest = min({4, 2, 9}) # 2: one argument, set.min
const tower = pow(2, 3) # 8: the same as 2 ^ 3
const span = range(1, 3) # {1, 2, 3}: the same as 1..3
```

With one set or list argument, `min` and `max` are `set.min`, `set.max`,
`list.min`, and `list.max`.

## Booleans

For Boolean operations, see the [operator table](#operators). There are no
separate Boolean functions. To test a collection of conditions with `all`
or `any`, see [quantifiers](#quantifiers).

## Sets

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `set.of(x, ...)` | `a... -> Set(a)` | The set of the arguments. | No |
| `set.empty()` | `-> Set(a)` | The empty set. The element type comes from the context. | No |
| `set.range(low, high)` | `Int, Int -> Set(Int)` | Inclusive range. | No |
| `set.insert(s, x)` | `Set(a), a -> Set(a)` | `s` with `x` added. | No |
| `set.remove(s, x)` | `Set(a), a -> Set(a)` | `s` without `x`. | No |
| `set.contains(s, x)` | `Set(a), a -> Bool` | `x in s`. | No |
| `set.is_empty(s)` | `Set(a) -> Bool` | `True` when `s` has no elements. | No |
| `set.union(s, t)` | `Set(a), Set(a) -> Set(a)` | `s union t`. | No |
| `set.intersect(s, t)` | `Set(a), Set(a) -> Set(a)` | `s intersect t`. | No |
| `set.difference(s, t)` | `Set(a), Set(a) -> Set(a)` | `s - t`. | No |
| `set.is_subset(s, t)` | `Set(a), Set(a) -> Bool` | `s subseteq t`. | No |
| `set.filter(s, keep)` | `Set(a), fn(a) -> Bool -> Set(a)` | `{x in s \| keep(x)}`. | No |
| `set.map(s, f)` | `Set(a), fn(a) -> b -> Set(b)` | `{f(x) for x in s}`. | No |
| `set.size(s)`, `s.size` | `Set(a) -> Int` | Number of elements. | No |
| `set.subsets(s)`, `s.subsets` | `Set(a) -> Set(Set(a))` | Every subset. The result has `2 ^ s.size` elements. | No |
| `set.pick(s)` | `Set(a) -> a` | `pick s`: one fixed element. `pick` is not supported on Apalache yet. | Yes: `pick has no element to choose (empty set)` |
| `set.to_list(s)` | `Set(a) -> List(a)` | The elements in value order. Needs a [value order](#value-order). | No |
| `set.max(s)` | `Set(a) -> a` | The largest element. Needs a value order. | Yes: `set.max requires a non-empty set` |
| `set.min(s)` | `Set(a) -> a` | The smallest element. Needs a value order. | Yes: `set.min requires a non-empty set` |

These functions take a set as their first argument, but they are listed under
their result type:

| Call | Result | Listed in |
| --- | --- | --- |
| `list.permutations`, `list.bounded` | A set of lists | [Lists](#lists) |
| `list.longest_common_prefix` | One list (it takes a set of lists) | [Lists](#lists) |
| `map.from_keys` | A map | [Maps](#maps) |

```talia fragment
const all_subsets = set.subsets({1, 2}) # {{}, {1}, {1, 2}, {2}}
const sorted = set.to_list({3, 1, 2}) # [1, 2, 3]: value order
const largest = set.max({3, 1, 2}) # 3
const evens = set.filter(1..6, fn(x) { x % 2 == 0 }) # {2, 4, 6}
```

## Lists

Indexes are zero-based.

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `list.of(x, ...)` | `a... -> List(a)` | The list of the arguments, in order. | No |
| `list.empty()` | `-> List(a)` | The empty list. | No |
| `list.append(l, x)` | `List(a), a -> List(a)` | `l + [x]`. | No |
| `list.concat(l, m)` | `List(a), List(a) -> List(a)` | `l + m`. | No |
| `list.first(l)` | `List(a) -> a` | The first element. | Yes: `list.first requires a non-empty list` |
| `list.rest(l)` | `List(a) -> List(a)` | Every element after the first. | Yes: `list.rest requires a non-empty list` |
| `list.length(l)`, `l.size` | `List(a) -> Int` | Number of elements. | No |
| `list.is_empty(l)` | `List(a) -> Bool` | `True` when `l` has no elements. | No |
| `list.contains(l, x)` | `List(a), a -> Bool` | `x in l`. | No |
| `list.filter(l, keep)` | `List(a), fn(a) -> Bool -> List(a)` | `[x in l \| keep(x)]`. Keeps order and duplicates. | No |
| `list.map(l, f)` | `List(a), fn(a) -> b -> List(b)` | `[f(x) for x in l]`. Keeps order and duplicates. | No |
| `list.is_prefix(p, l)` | `List(a), List(a) -> Bool` | `True` when `l` starts with `p`. | No |
| `list.is_strict_prefix(p, l)` | `List(a), List(a) -> Bool` | `True` when `l` starts with `p` and `p` is shorter. | No |
| `list.remove_at(l, i)` | `List(a), Int -> List(a)` | `l` without position `i`. | Yes: `list.remove_at index is out of range` |
| `list.remove_all(l, x)` | `List(a), a -> List(a)` | `l` without any element equal to `x`. | No |
| `list.longest_common_prefix(ls)` | `Set(List(a)) -> List(a)` | The longest list that is a prefix of every list in `ls`. | Yes: `list.longest_common_prefix requires a non-empty set` |
| `list.to_set(l)` | `List(a) -> Set(a)` | The elements, without order or duplicates. | No |
| `list.index_of(l, x)` | `List(a), a -> Int` | The first index of `x`. | Yes: `list.index_of element is absent` |
| `list.rotate(l, n)` | `List(a), Int -> List(a)` | Left rotation by `n` modulo the length: `list.rotate([1, 2, 3], -1) == [3, 1, 2]`. An empty list stays empty. | No |
| `list.rotations(l)` | `List(a) -> Set((Int, List(a)))` | Every `(n, list.rotate(l, n))` for `n` in `0..l.size - 1`. | No |
| `list.lex_leq(l, m)` | `List(Int), List(Int) -> Bool` | Lexicographic less-than-or-equal. A prefix is less than or equal to the longer list. | No |
| `list.permutations(s)` | `Set(a) -> Set(List(a))` | Every list that has each element of `s` once. The empty set gives `{[]}`. | No |
| `list.bounded(s, n)` | `Set(a), Int -> Set(List(a))` | Every list over `s` with a length from 0 to `n`. | Yes: `list.bounded length must be nonnegative` when `n < 0` |
| `list.max(l)` | `List(a) -> a` | The largest element. Needs a [value order](#value-order). | Yes: `list.max requires a non-empty list` |
| `list.min(l)` | `List(a) -> a` | The smallest element. Needs a value order. | Yes: `list.min requires a non-empty list` |

```talia fragment
const turns = list.rotations([1, 2, 3]) # {(0, [1, 2, 3]), (1, [2, 3, 1]), (2, [3, 1, 2])}
const back_one = list.rotate([1, 2, 3], -1) # [3, 1, 2]
const orders = list.permutations({1, 2}) # {[1, 2], [2, 1]}
const short_lists = list.bounded({1}, 2) # {[], [1], [1, 1]}
const where = list.index_of([5, 6, 5], 5) # 0: the first index
```

`list.permutations` and `list.bounded` grow fast, and the checker warns about
`list.permutations` of more than nine elements. See
[cost warnings](semantics.md#cost-warnings).

## Maps

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `map.from_keys(keys, f)` | `Set(k), fn(k) -> v -> Map(k, v)` | `{key in keys \|-> f(key)}`. | No |
| `map.insert(m, k, v)` | `Map(k, v), k, v -> Map(k, v)` | `m` with key `k` set to `v`, added or replaced. The same as `{..m, k: v}`. | No |
| `map.keys(m)`, `m.keys` | `Map(k, v) -> Set(k)` | The key set. | No |
| `map.size(m)`, `m.size` | `Map(k, v) -> Int` | Number of keys. | No |
| `map.sum_on(m, keys)` | `Map(k, Int), Set(k) -> Int` | The sum of `m[key]` for each `key` in `keys`. The empty set gives 0. | Yes: `map lookup key is absent` |

```talia fragment
const balance = {"a": -2, "b": 5}
const total = map.sum_on(balance, {"a", "b"}) # 3
const updated = {..balance, "c": 1} # {"a": -2, "b": 5, "c": 1}
const same = map.insert(balance, "c", 1) # the same map as updated
const squares = map.from_keys({1, 2}, fn(k) { k * k }) # {1: 1, 2: 4}
```

`map.insert` on a fixed-key state map (`state m[keys]: V`) is a compile error,
because that map cannot get new keys. Write one key with `m'[k] = v`:

```talia fragment
const keys = {1, 2}
state m[keys]: Int

action set_one {
  # next { m' = map.insert(m, 1, 5) } # error: "m has a fixed key set; write one key with m[k] = v"
  next { m'[1] = 5 } # writes one existing key
}
```

A map cannot hold function values.

## Options

`Option(a)`, also written `a?`, has the constructors `Some(value: a)` and
`None`. It is in the core prelude, so it needs no `use` line. See
[option](functions-and-types.md#option).

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `option.unwrap_or(o, d)`, `unwrap_or(o, d)` | `Option(a), a -> a` | The value in `Some`, or `d` for `None`. `o ?? d` is the short form. | No |
| `option.has_value(o)`, `has_value(o)` | `Option(a) -> Bool` | `True` for `Some`, `False` for `None`. | No |
| `option.map(o, f)`, `map(o, f)` | `Option(a), fn(a) -> b -> Option(b)` | `Some(f(x))` for `Some(x)`, and `None` for `None`. | No |

`o.value` reads the payload only after a test proves that `o` is not `None`,
such as `o != None && o.value > 0`. Without the test it is a compile error, not
a runtime error.

```talia fragment
const o: Int? = Some(3)
const positive = o != None && o.value > 0 # True: o.value is read after the test
const fallback = None ?? 7 # 7
const doubled = option.map(o, fn(x) { x * 2 }) # Some(6)
```

## Quantifiers

| Call | Types | What it does | Partial |
| --- | --- | --- | --- |
| `all(s, p)` | `Set(a), fn(a) -> Bool -> Bool` | `True` when `p` holds for every element. | No |
| `any(s, p)` | `Set(a), fn(a) -> Bool -> Bool` | `True` when `p` holds for at least one element. | No |
| `all values` | `Set(Bool) -> Bool`, `List(Bool) -> Bool` | `True` when every element is `True`. | No |
| `any values` | `Set(Bool) -> Bool`, `List(Bool) -> Bool` | `True` when some element is `True`. | No |

The binder forms `all x in d { p }` and `any x in d { p }` accept a set or a
list as the domain, while the callback forms `all(s, p)` and `any(s, p)` accept
a set only. Every domain must be finite. See [quantifiers](language.md#quantifiers).

## Strings, records, and tuples

These types have no built-in functions. They have value forms only:

| Form | What it does |
| --- | --- |
| `"text"` | A `String` literal. Strings support `==` and `!=`, and can be set elements and map keys. They have no [value order](#value-order). `pick` over strings is deterministic, in order of first appearance in the model. |
| `Name(field: value, ...)` | Builds a record or a message value. |
| `Name(..record, field: value)` | Copies a record and replaces the named fields. |
| `record.field` | Reads a field. On a message type, it reads only a field that every constructor has. |
| `(a, b)` | A tuple with two or more positions. |
| `tuple.0`, `tuple.1` | Reads a zero-based tuple position. A position that does not exist is a compile error. |

See [records](functions-and-types.md#records) and [strings](language.md#strings).

## Prefix-free names

| Name | First argument | Calls |
| --- | --- | --- |
| `abs`, `div`, `mod`, `pow`, `range` | `Int` | `int.abs`, `int.div`, `int.mod`, `int.pow`, `set.range` |
| `contains`, `is_empty`, `filter` | set or list | `set.` or `list.` form |
| `min`, `max` with one argument | set or list | `set.min`, `set.max`, `list.min`, `list.max` |
| `min`, `max` with two arguments | `Int` | integer `min` and `max` |
| `map` | set, list, or option | `set.map`, `list.map`, `option.map` |
| `insert`, `size` | set or map | `set.` or `map.` form |
| `remove`, `union`, `intersect`, `difference`, `is_subset`, `subsets`, `to_list` | set | `set.` form |
| `from_keys` | set | `map.from_keys` |
| `longest_common_prefix`, `permutations`, `bounded` | set | `list.` form |
| `append`, `concat`, `first`, `rest`, `length`, `is_prefix`, `is_strict_prefix`, `remove_at`, `remove_all`, `to_set`, `index_of`, `rotate`, `rotations`, `lex_leq` | list | `list.` form |
| `keys` | map | `map.keys` |
| `unwrap_or`, `has_value` | option | `option.` form |

`size(l)` on a list is an error. For the length of a list, write `length(l)` or
`l.size`, as the error message also says:
"size needs a set or a map; l is List(Int); use length(list) or .size".

The members `.size` (set, list, map), `.keys` (map), and `.subsets` (set) are
the same as the calls, but a record field with the same name takes precedence.

**Name precedence and shadowing:** A `fn` in the same file, or one named
explicitly in `use g { name }`, shadows the unprefixed built-in. A name brought
in only by `use g *` causes a compile error
("max is ambiguous here: the built-in max, or cell.max ..."). To avoid it, write `g.name(...)` or list
the name in the import instead. A loaded module does not see functions of the importing file,
so bare calls there resolve to built-ins. Prefixed calls such as `set.size(xs)`
always resolve to the built-in:

```talia fragment
fn max(a: Int, b: Int) -> Int { if a > b { a } else { b } } # this file's max shadows the built-in
const larger = max(2, 3)        # calls this file's max
const largest = set.max({2, 3}) # a prefixed call always reaches the built-in
# with use cell * instead, where cell.tal declares max, a bare max(2, 3) is ambiguous: write cell.max(2, 3)
```

Use `map.sum_on(m, m.keys)` to sum the whole map. If you select a key that is absent, every
engine reports a runtime error. Z3 also requires a
[finite cover for the keys](semantics.md#engine-lowering-and-implementation-notes).

## Standard libraries

Use `use talia:...` to import a library. The [standard library reference](libraries.md)
lists the available modules and their functions.
