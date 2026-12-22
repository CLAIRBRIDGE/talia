# Processes, modules, and refinement

A `process` tracks the stage of each actor in a model. When several actors or subsystems share a
design, put that design in a module. Import its names with `use`, create instances with `inst`
and state their assumptions with `assume`.

You can also use a module as a reference specification. A `maps` declaration describes how to
read its state from the detailed model, and `refines` checks the resulting behavior. The
[language reference](language.md) covers the underlying declarations, actions and specs.

## Processes

A `process` gives each member of a set a stage. The headers of its member
actions guard and move the stage, so an action does not repeat
`require pc[self] == A` and `pc'[self] = B`. Each action stays one atomic step
that can occur whenever it is enabled.

<!-- figure:ProcessDesugarFigure -->

```talia
const ids = 1..3

# makes type Phase, state phase[ids]: Phase, and phase = Idle for each id
process worker(ids) tracks phase: Phase start Idle {
  Idle
  Busy
  Done
}

state jobs: 0..5

init { jobs = 5 }

# guard: phase[self] == Idle; the header adds phase'[self] = Busy
action take(self: worker[Idle -> Busy]) {
  require jobs > 0
  next { jobs' = jobs - 1 }
}

# guard: phase[self] == Busy; the body writes Idle or Done
action finish(self: worker[Busy -> {Idle, Done}]) {
  next { phase'[self] = if jobs > 0 { Idle } else { Done } }
}

step { worker } # = choose self in ids { worker(self) }

invariant done_only_when_empty {
  all self in ids { phase[self] == Done => jobs == 0 }
}

spec main {
  allow Deadlock
}
```

The declaration `process worker(ids) tracks phase: Phase start Idle { ... }`
makes these declarations:

- `type Phase` with the listed stages;
- `state phase[ids]: Phase`, at the place of the `process` in the state order;
- `phase = {self in ids |-> Idle}` in `init`, only when `start` is present.
  Without `start`, `init` writes `phase`;
- the group action `worker(self)`, which chooses one of its members.

A parameter `self: worker[...]`, which can have any name, makes the action a
member of `worker`. The header in the brackets gives the stage that
the member moves from (the source) and the stages that it moves to (the
targets):

| Header | Guard | Stage write |
| --- | --- | --- |
| `worker[A -> B]` | `require phase[self] == A` | Added to each `next`: `phase'[self] = B`. A path with no transition gets `next { phase'[self] = B }`, so the step only moves. |
| `worker[A -> {B, C}]` | `require phase[self] == A` | Written by the body on each path, to one of the targets. A target set can hold the source stage. |
| `worker[A]` | `require phase[self] == A` | None. Short for `worker[A -> A]`. The body needs a transition. |
| `worker[{A, B} -> C]` | `require phase[self] == A \|\| phase[self] == B` | As for one target. |
| `worker[_ -> C]` | None: any stage | As for one target. |
| `worker[_ - {A, B} -> C]` | `require phase[self] != A` and `require phase[self] != B` | As for one target. |

With a target set, the compiler checks each written stage when each arm is a
stage literal, and otherwise the check runs during exploration and reports a
located error. An `if` inside `next` that writes the stage needs an `else` that
writes it too, unless the source stage is also a target.

One member of the process group takes each step. These forms are equivalent.

```talia fragment
step { worker }
```

```talia fragment
step { choose self in ids { worker(self) } }
```

The group includes only actions whose sole parameter is the process member
and that aren't marked `env`. The clause `fair worker` applies separately
to each member.

If an action takes another parameter, name it explicitly in `step` and in
any `fair` clause. Here the destination is an extra argument, so the group omits `send`.

```talia skip=worker-declared-above
action send(self: worker[Idle -> Busy], to: Int) {
  require to > 0
  next {}
}
```

When the process set is an integer range, such as `1..3`, or a `const` or
`derived` name declared as one, a member parameter has that range as its type,
as if the author wrote `self: 1..3`. A call with a value outside the set is a
range error. For any other set, such as `param ids: Set(Int)`, the parameter has
no range.

- When emitting TLA+, the compiler can prove that `self` belongs to `ids` if `choose self in ids`
  binds it, as in `step { worker }`. It can also use a state set initialized from `set.subsets(ids)`
  if every write preserves that subset. In either case it omits the call's range check and the
  domain checks for `phase[self]`, so the process adds no checks.

The compiler reports these errors, shown here with the `worker` process above:

| Fault | Example | Message |
| --- | --- | --- |
| a header stage that the process does not list | `self: worker[Idle -> Lost]` | "Lost is not a stage of process worker; its stages are Idle, Busy, Done" |
| a process that the file does not declare | `self: crew[Idle -> Busy]` | "crew is not a process declared in this file" |
| two headers on the same process in one action | `action a(self: worker[Idle -> Busy], other: worker[Busy -> Done])` | "this action already has an edge on process worker at parameter self; one action moves one stage of a process" |
| a write to the stage state outside a member of its process, in an `update` too | `action reset { next { phase'[1] = Idle } }` | "phase is the stage of process worker; only its members write it, with a parameter such as self: worker[S -> T]" |
| a write of `phase'[other]` from a member | `next { phase'[other] = Done }` in a member | "a member writes only phase'[self], the stage of its own process" |
| a write of `phase'[self]` in a member with one target | `next { phase'[self] = Busy }` in `take` | "the header sets phase'[self] = Busy; remove this write" |
| a write of `phase'[self]` in a member that keeps its stage | `next { phase'[self] = Busy }` under `worker[Busy]` | "this member keeps its stage; remove this write of phase" |
| a member that keeps its stage and has no transition | `action wait(self: worker[Busy]) { require jobs > 0 }` | "this step changes nothing; write `next {}`" |
| a member that changes its stage and ends a path by invoking another action | `action take(self: worker[Idle -> Busy]) { tick }` | "a member that changes its stage ends each path in next; this path invokes an action, so phase'[self] has no write" |
| a process name that is also the name of a constant, a type, a state or an action | `const worker = 1` | "process worker has the name of a constant; the process declares the action worker" |

The compiler warns when no process member reaches a stage. The JSON warning is `unreached_stage`.

- The compiler counts the start stage as reachable. Without `start`, it counts the stage literals in
  `init`. If the initializer uses other expressions, the compiler skips the `unreached_stage`
  warning for this process.
- For the reachability warning, a source of `_` counts every target as reachable. A self-loop alone
  does not establish that a stage is reachable.

```talia fragment
process worker(ids) tracks phase: Phase start Idle {
  Idle
  Busy
  Done # warning: no action reaches stage Done of process worker
}
action take(self: worker[Idle -> Busy]) { next {} } # the only member: it reaches Busy
```

`process`, `tracks` and `start` are keywords only in a `process` declaration,
and elsewhere they are plain names, such as a field `process: Int`.

## Modules, imports, and visibility

The `use` declaration brings names into scope and `inst` specifies how a component contributes to the
model. Files in the same project share one model. For example, importing `talia:channel` makes
the module available without creating a queue.

- `inst c = m(...)` creates one component with its own state and actions. Two instances of the
  channel module, `requests` and `replies`, maintain independent queues.
- `inst cs[i in D] = m()` creates a map of components keyed by `D`, like `Map(D, Worker)`. Read
  an instance's state with `cs[i].n` and call its action with `cs[i].tick`.
- `inst a = m() maps { ... }` computes a reference state from existing variables, for example
  `count = completed.size`. Use `refines a` to check each step against the reference spec.

The checker needs a fixed state layout without heap allocation. Talia therefore expands plain
and indexed instances into state variables before checking. Mapped instances add no state.

<!-- figure:InstanceKindsFigure -->

### Imports and visibility

Each `.tal` file is a module. Talia loads the entry file and the files that it
reaches through `use` lines, and ignores other files beside the entry file. A path
is relative to the project root, uses `/`, and omits `.tal`:

```talia fragment
use state * # every name of state.tal, unqualified
# actions/advance.tal under the namespace advance_actions;
# the name advance is also imported unqualified
use actions/advance as advance_actions { advance }
use talia:functions # a bundled library: functions.sum_on(...)
```

**Project root and paths:**

- The project root is the nearest ancestor directory that contains `talia.toml`.
  If there is none, it is the entry file's directory.
- `.` and `..` segments are invalid.
- Path case must match the filesystem exactly.

The last path segment is the default namespace, and `as` changes it:

| Form | Brings in | Qualified access | Notes |
| --- | --- | --- | --- |
| `use state` | the namespace `state` only | `state.name` | |
| `use actions/advance as advance_actions` | the namespace `advance_actions` only | `advance_actions.name` | `as` changes the namespace. |
| `use state { a, b }` | the listed names, unqualified | `state.name` | |
| `use state *` | every name, unqualified | `state.name` | A name from `*` that is also a built-in name is ambiguous in a bare call, which is a compile error. The qualified form remains available. |
| `use state { * }` | as `use state *` | `state.name` | Accepted, but `talia fmt` rewrites it to `*`. |

Use either `*` or an explicit list of imported names in a single import.

Loaded project files form one model and may read or write imported state. Across
all loaded files there is at most one `init` and one `step`. Scenarios may bind
an imported parameter by qualification, such as `scenario small { state.N = 3 }`.

A module can use only its own declarations and those of files it loads. If you refer to a name
declared only in the entry file, the compiler points to the use in the module, for example
`cell.tal:6:15: unknown name limit` or `unsupported type Node` for a type. The
parameters of an instance are the way to pass a value or a type into a module.

Every named top-level declaration may be prefixed with `pub`:

- Within a project, `pub` has no effect.
- A `talia:` built-in library exposes only its `pub` declarations. A use of
  another name is reported with the message that it is not public.
- `init` and `step` cannot be `pub` because they belong to the whole model and
  have no name.

```talia fragment
# cell.tal, loaded by the entry file with use cell
pub state n: 0..3          # pub has no effect inside one project
fn grow(k: Int) -> Int { k + limit } # error in cell.tal: unknown name limit, if only the entry file declares limit
```

[Projects and dependencies](../learn/projects-and-dependencies.md) explains how
`talia add` updates `talia.toml` and how `talia.lock` pins Git packages.
For imports with the `talia:` prefix, see [Standard libraries](libraries.md).

### Stateful instances

Use `inst` to embed a reusable state machine (such as a bounded channel) inside
your model with its own copy of state and actions. A `use` line adds names only
and adds no state or action of a stateful library, while an ordinary instance
copies the module's state and actions and fixes every module parameter:

```talia fragment
use talia:channel

type Request { Get }
type Reply { Ok }

inst requests = channel(msg = Request, cap = 3) # own buffer: List(Request)
inst replies = channel(msg = Reply, cap = 1) # own buffer: List(Reply)

action enqueue { requests.send(Get) }
action answer { replies.send(Ok) }
action consume { replies.receive }
invariant bounded { requests.buffer.size <= 3 && replies.buffer.size <= 1 }
```

- **Type and constant parameters:** `param msg: Type` inside a stateful module
  is a type parameter. Talia substitutes its binding when it expands the
  instance into plain state, so engines see concrete state such as
  `List(Request)`. Instance parameters are fixed constant expressions and cannot
  read state or a state-reading derived value. A scenario cannot replace an
  instance parameter.
- **Type and range checks on arguments:** Each argument is checked against its
  `param` annotation like a scenario value. The table below uses
  the `box` module that follows.
- **Access:** Public instance state may be read across a package boundary, but
  only the instance's own actions and updates may write it. Modules of the same
  project keep write access to all state of the project.
- **Initialization:** An instance keeps the module's `init`, so pass a module
  parameter when different instances need different starts.

| Argument fault | When | Message |
| --- | --- | --- |
| wrong type, such as `inst bad = box(msg = Reply, cap = True, initial = [])` | compile error at the argument | "incompatible types: <param type> and <argument type>" |
| outside a declared range, such as `inst bad = box(msg = Reply, cap = 0, initial = [])` | stops each job before the first state, at the argument. This holds for each index of an indexed instance, for `maps` and for nested instances | "<param> is outside its declared range" |

For example, a reusable module `box.tal` can take a type parameter, a ranged
constant parameter, and a starting value:

```talia fragment
# box.tal
param msg: Type           # type parameter: substituted when the instance is expanded
param cap: 1..10          # ranged parameter: checked on every inst argument
param initial: List(msg)  # lets each instance choose its own starting value

pub state items: List(msg)

init {
  items = initial
}

pub action push(x: msg) {
  require items.size < cap
  next { items' = items + [x] }
}
```

Instantiating `box` fixes all three parameters and gives each instance its own
concrete state and starting value:

```talia fragment
use box

type Request { Get }
type Reply { Ok }

inst inbox = box(msg = Request, cap = 3, initial = [])      # items: List(Request), starts empty
inst outbox = box(msg = Reply, cap = 1, initial = [Ok])     # items: List(Reply), starts with [Ok]
# inst bad = box(msg = Reply, cap = 0, initial = [])        # fails before state 0: cap outside 1..10
```

The dot reads instance members: state, derived values, properties, and nested
instances, recursively. Each instance on a path takes one index when it is
indexed and none when it is plain, such as `os[i].bs[j].n` or `os[i].b.n`:

```talia fragment
invariant valid {
  # counter: an instance in this model; nonneg: a property of its module
  # fifo: an instance in this model; in_chan: an instance inside fifo's module;
  # value: a state of in_chan's module
  counter.nonneg && fifo.in_chan.value >= 0
}

invariant nested {
  # os: indexed instance here; bs: indexed instance in os's module;
  # b: plain instance in os's module; n: a state of the innermost module
  all i in 0..1 { all j in 0..1 { os[i].bs[j].n >= 0 && os[i].b.n >= 0 } }
}
```

Any other form is a compile error:

| You write | Error |
| --- | --- |
| an index on a plain instance, `o.b[1]` | "instance o.b is not indexed" |
| no index on an indexed instance, `os.bs` | "indexed instance os.bs needs an index" |
| two indexes, `cs[1][2]` | "wrong index count for instance cs; it takes one index" |

A type or a constructor of the module is shared by all instances (`cs.Red` is
`Red`), for ordinary and mapped instances alike:

```talia fragment
invariant same_red { cs.Red == cell.Red } # cs is an instance of cell.tal, which declares Red
```

Functions and updates use the functional form, in which you pass the instance as
the first argument. This argument is the selector: its module selects the declaration, and
the selector disappears when the instance is expanded into plain state:

```talia fragment
invariant enough { plus(counter, 1) > 0 }

action receive {
  next {
    rcv(in_chan)
    queue' = queue + [in_chan.value]
  }
}
```

- Nested and indexed selectors work too, such as `plus(cluster.nodes[n], 1)`.
- Actions keep the instance syntax in `step`, for example
  `step { counter.inc }`.
- A function or update is not a method: write `plus(counter, 1)`, not
  `counter.plus(1)`.
- A mapped instance may call its module's functions, which then read the mapped
  state, but it may not call updates, because it owns no state.

A loaded module alias qualifies a declared type wherever a type is accepted,
as in `state color: palette.Color`. An instance can qualify its module's type as
well: `state saved: light.Color`. These spellings, and an unqualified `Color`
imported with `use palette *`, all name the same type.

A module parameter may also be an operator, for example `param constraint:
fn(Node, Node) -> Bool`. An instance supplies a named function or lambda whose
argument and result types match the annotation.

### Indexed instances

Use an indexed instance when you want a family of identical components (one per
element of a finite set) without copying the module. Talia lifts each state
variable into a map over the index and adds the index to each action instead of
copying the source once per element:

```talia fragment
use node # node.tal declares param id: Int and action tick

param ids: Set(Int)
inst nodes[n in ids] = node(id = n) # one node per id; state becomes a map over ids
step { choose n in ids { nodes[n].tick } }
spec main { fair nodes[n].tick } # n is a fresh placeholder variable: fair for every index
```

- **Index domain:** the domain (such as `ids`) must be a finite parameter set,
  an enum, or an integer range (such as `1..3`).
- **Fairness on indexed instances:**
  - To apply fairness at every index, use a fresh variable and a bare action name, as in
    `fair nodes[i].tick`.
  - To apply fairness at a single index, write the call with parentheses, as in
    `fair nodes[1].send(Ping)` or `fair nodes[1].tick()` for an action without arguments.

  | You write | Valid? | Meaning or message |
  | --- | --- | --- |
  | `fair cs[i].go` | yes | fair at every index. `i` is a fresh placeholder variable |
  | `fair cs[1].go()` | yes | fair at index 1 only |
  | `fair cs[1].go` | no | "fair cs[1].go: an index of a fair line with no call must be a free name (1 is a value); write fair cs[1].go() for the fairness of the one index 1, or fair cs[i].go, where the free name i means each index" |
  | an expression, such as `fair cs[k + 1].go` | no | the same message, with `(k + 1 is a value)` |
  | a declared name, such as `fair cs[limit].go` | no | the same message, with `(limit is a declared name)` |
  | one placeholder at two indexes, such as `fair os[i].bs[i].go` | no | the same form of message, with the reason "the name i stands for two indexes, but each free name of a fair line with no call means each index on its own" |

  ```talia fragment
  spec main {
    fair nodes[i].tick         # every node in ids (i is a fresh placeholder)
    fair nodes[1].tick()       # only node 1 (parentheses target one instance)
    fair nodes[1].send(Ping)   # only node 1 sending Ping
    # fair nodes[1].tick       # compile error: use a placeholder name, or add ()
  }
  ```

- **Names in output:** reports, traces, views, and CLI selection keep the dotted
  and indexed names you wrote in source, such as `requests.buffer`.

Each module instance gets a job for each property. For an indexed declaration
such as `inst cs[i in D] = m()`, one job checks the property at every index.

Use the same qualified name to set the expectation (`expect ... for cs.P`),
select the job in a spec (`check cs.P`) or select it on the command line
(`--property cs.P`).

```talia fragment
use cell # cell.tal declares invariant small { n <= 2 }

param nodes: Set(Node)
inst cs[i in nodes] = cell(id = 1)
spec main { expect Holds for cs.small } # one job: small at every index of cs
```

| Result | Meaning |
| --- | --- |
| failure of `cs.P` | names the index, such as `cs[1].P`, or `os[1].bs[0].P` for a nested instance |
| `D` is empty | the job holds and the report marks it "always true" |
| `reach r`, the job `cs.r` | `Witness` when each index has its own witness. `Unreachable` names the first index with none. `BoundedUnreachable` names the first index with no witness within the bound |

Two cases are not checked yet and give a compile warning:

- an index set named in `symmetric`, as in `inst cs[i in nodes] = cell(id = 1)`
  with `symmetric nodes` in the spec;
- an index value that is a tuple, a record or a set, as in
  `inst ps[p in pairs] = cell(id = 1)` where `pairs` is a `Set((Int, Int))`.

### Assumptions

`assume name { expression }` guards against invalid scenario inputs by checking
a Boolean condition on parameters and constants. Talia checks it at the start
of each run of each scenario. A false assumption stops the run with a located
error:

```talia fragment
param limit: Int

assume limit_positive {
  limit > 0
}
```

Talia evaluates each module's `assume` clauses with the arguments supplied to `inst`. It checks
every index of an indexed instance and follows nested instances through every level. If an
assumption fails, the diagnostic lists the `inst` sites from outermost to innermost, followed by
the `assume` site.

```text
Talia cell.tal[main.tal::c]:3:25: assumption is false; inst c at main.tal:3:1, then assume limit_positive at cell.tal:3:1
```

For an indexed instance the diagnostic identifies one failing index, such as `inst cells[0]`.
This check can expose a false assumption when you port a model from TLA+, because TLC skips the
`ASSUME` clauses of modules loaded with `INSTANCE`.

### Refinement (`refines`)

In `lock.tal`, `acquire` takes a free lock and `release` gives it up. The implementation in
`lease_lock.tal` adds TTL leases, heartbeats and clock ticks. An active lease must still prevent
a direct transfer from client 1 to client 2.

Instead of restating the rules for ownership and expiry, use one getter in `maps` to recover the
original lock state. Then add `refines spec_lock.main` to check the implementation against the
original contract.

```talia fragment
inst spec_lock = lock(clients = clients) maps {
  owner = if ttl > 0 { holder } else { None }
}
```

When Talia explores `lease_lock.tal`, it checks that each initial state maps
to a valid initial state of `lock.tal`. It then follows the mapped owner.
Each step must leave the owner unchanged (an internal step) or make a move
the reference lock allows. A violation produces a counterexample trace.

The mapped run must also satisfy the reference spec's `fair` and `strong fair`
clauses.

First, the simple lock `lock.tal`:

```talia fragment
# lock.tal: simple contract — one owner at a time, no stealing
param clients: Set(Int)
state owner: Option(Int)

init { owner = None }

action acquire(c: Int) {
  require owner == None
  next { owner' = Some(c) }
}

action release(c: Int) {
  require owner == Some(c)
  next { owner' = None }
}

step {
  choose c in clients {
    choose {
      acquire(c)
      release(c)
    }
  }
}

spec main { allow Deadlock }
```

Now the detailed design `lease_lock.tal`. When `ttl` reaches `0`, the lease has
expired even though `holder` still holds the previous client, so `maps` treats
any `ttl == 0` state as having `owner = None`:

```talia fragment
# lease_lock.tal: distributed lock with TTL leases and heartbeats
use lock

const clients = {1, 2}
state holder: Option(Int)
state ttl: 0..2

inst spec_lock = lock(clients = clients) maps {
  owner = if ttl > 0 { holder } else { None } # expired leases have no owner
}

init {
  holder = None
  ttl    = 0
}

action acquire(c: Int) {
  require ttl == 0
  next {
    holder' = Some(c)
    ttl'    = 2
  }
}

action renew(c: Int) {
  require ttl > 0 && holder == Some(c)
  next { ttl' = 2 } # internal step: owner stays Some(c)
}

action tick {
  require ttl > 0
  next { ttl' = ttl - 1 } # ttl 2 -> 1 is internal; ttl 1 -> 0 matches lock.release
}

action release(c: Int) {
  require ttl > 0 && holder == Some(c)
  next { ttl' = 0 } # matches lock.release
}

step {
  choose {
    tick
    choose c in clients {
      choose {
        acquire(c)
        renew(c)
        release(c)
      }
    }
  }
}

spec main {
  allow Deadlock
  refines spec_lock.main
}
```

Checking `lease_lock.tal` verifies that every start state and transition
collapses onto `lock.tal` (both graphs are shown for `clients = {1, 2}`):

<!-- figure:RefinementStatesFigure -->

In the timeline, client 1 keeps the lock through `renew` and the first `tick`.
Both are internal steps because the mapped owner stays at `Some(1)`.

Changing the guard in `acquire` to `require ttl <= 1` would let client 2
take the lock directly from client 1. That jump to `Some(2)` violates `refines`.

<!-- figure:RefinementTimelineFigure -->

The same refinement rules apply to other models.

- **Start states:** every concrete `init` state must map to a valid start state
  of the reference spec.
- **Every step:** every concrete transition must either match a transition of
  the reference spec or leave all mapped variables unchanged.
- **Fairness:** every `fair` / `strong fair` clause of the reference spec must
  hold after mapping.
- **Indexed instances:** an indexed mapped instance is checked for every index.
- **Multiple specs:** if the reference module declares more than one `spec`,
  qualify the name (`refines spec_lock.main`). Leaving it unqualified is a
  compile error listing the available specs.

A refinement counterexample preserves the concrete trace. Each JSON step can also include a
`mapped` object keyed by instance name, such as `"spec_lock"` or `"abstract[Node1]"` for an
indexed instance. All other trace fields stay the same.

For example, this weaker guard in `lease_lock.tal` lets a second client steal an active
lease when `ttl == 1`.

```talia fragment
action acquire(c: Int) {
  require ttl <= 1
  next {
    holder' = Some(c)
    ttl'    = 2
  }
}
```

The failing step in the counterexample includes the following `mapped` object.

```json
{
  "spec_lock": {
    "owner": {
      "record": "Some",
      "fields": {
        "value": 2
      }
    }
  }
}
```

**Abstract constraints are ignored:** `refines` checks against the reference
spec's `init`, `step`, and `fair` clauses only. It ignores any `constraint` or
`action constraint` in the reference spec and prints a warning (without changing
results or exit status):

```report excerpt
warning: refines m is checked against abs without the constraint of spec main, and this run does not check that the mapped states keep it (a complete native search does); a property that holds for abs alone only under that constraint does not carry over
```

The message says `the action constraint`, or `the constraint and the action
constraint`, when those clauses are present. Abstract `view`, `symmetric`,
`allow`, `check`, and `expect` clauses emit no warning.

| Engine | Refinement safety (init + steps) | Abstract fairness |
| --- | --- | --- |
| Native | Checked | Checked |
| TLC | Checked | Checked |
| Z3 | Checked | Checked with bounded lasso search |
| Apalache | Checked | `NotChecked` (as for every temporal property) |

Native, TLC, Apalache, and Z3 check refinement safety through the
initial-invariant and step-invariant machinery.

**Parameterized `fair` in the reference spec:** When the reference spec writes
`fair t` on a parameterized action, Talia checks fairness for every argument
combination `t` can receive from `choose` domains in the reference `step` (in
TLA+, `\A x \in D : WF_vars(t(x))`):

```talia fragment
# in the reference module, with const pairs = {(1, 2), (2, 1)}
step { choose (i, j) in pairs { t(i, j) } }
spec main { fair t } # checks two fair instances: t(1, 2) and t(2, 1)
```

Native, TLC, and Z3 check the same instances, including for indexed mapped
instances. A `choose` domain that reads state is a compile error, so write each
instance explicitly (`fair t(1)`, `fair t(2)`).

### Refinement mappings (`maps`)

The [lock example](#refinement-refines) uses `maps` to compute the reference state without
adding state variables. Each line defines the value of one reference variable in terms of the
current model.

Every reference variable needs a mapping. If you omit a variable, Talia uses the state variable
of the same name in the current model. Mapping expressions must be unprimed and may read state,
derived values, parameters, constants and functions.

Another example, where the reference spec is a counter and the detailed model
keeps a set `completed`:

```talia fragment
use counter # counter.tal declares: state count, state phase

inst sequential = counter(limit = limit) maps { # adds no state
  # reference-spec variable = expression over this model's state
  count = completed.size
  phase = public_phase
}
```

You can still read mapped state, derived values, and properties through the
instance (`sequential.count`, `sequential.nonneg`). The reference module's
actions act as step checks rather than runnable choices in your model's `step`.
An indexed mapped instance uses its index inside the mapping and reads with the
usual index syntax:

```talia fragment
inst abstract[node in nodes] = counter(limit = 2) maps {
  count = completed[node]
}
```

Rules for a mapped module:

- Talia checks the mapped module independently, even without `refines`. A construct rejected in a
  plain instance produces the same error under `maps`. The mapped module must have a `step` block
  ("cell has no step").
- **Which properties run:** A property of a mapped instance becomes a checked
  job only when your spec names it in `expect ... for` or in `check`. An
  `assert` inside an action of the mapped module is always a job (see below).
- **Range checks require `refines`:** Without `refines`, native, TLC, Apalache,
  and Z3 accept a mapped value outside the module's declared range. With
  `refines`, all four report `<state> is outside its declared range`:

  ```talia fragment
  # cell.tal declares state n: 0..3
  # a step to x = 4 maps n = 4: error only when the spec has `refines c`
  inst c = cell() maps { n = x }
  ```

- **Mapped step invariants:** A step invariant of a mapped instance (such as
  `expect Holds for sequential.by_one`) runs on native, TLC, Apalache, and Z3
  on every step that changes a mapped variable, as a property of an `INSTANCE`
  does in TLA+ (a step that leaves mapped values unchanged cannot break it). An
  indexed mapped instance is not accepted directly in `expect`, so write
  `all i in 1..2 { abstract[i].by_one }` as a step invariant of your model
  instead.

**Assertions inside a mapped module:**

An `assert` inside a mapped module cannot run directly because the module's
actions do not run. Instead, Talia asks whether a step of this model **fits a
call** of the module: the call's guards hold on the mapped state before the step,
and its writes give the mapped state after the step. The job fails when a step
fits a call whose assertion is false:

```talia fragment
# cell.tal: state n; action go(k) with require n == 0 && k in 1..2, assert not_two { k != 2 }, next { n' = 1 }
inst c = cell() maps { n = x } # this model has state x
# a step x: 0 -> 1 maps to n: 0 -> 1, which fits go(1) and go(2);
# not_two is false at go(2), so the job c.not_two fails
```

<!-- figure:MappedAssertFigure -->

- Talia creates a job for each assertion in a mapped module's actions, even
  if the spec omits `check`. Select the job by its qualified name with
  `check`, `expect ... for` or `--property`. Examples include `c.ok` for a
  single instance, `cs.ok` for an indexed group and `o.c.ok` for a nested instance.
- A mapped instance never runs its own actions. Its assertion job examines the concrete model's
  steps, including steps that preserve all mapped values or even the entire state. It skips implied
  stuttering and the failure step of an assertion in the concrete model. So `assert` has one meaning in a module under
  `maps` and in a plain model.
- The job fails when a concrete step fits a call made by the module's own `step`
  block (one call per `choose` domain value on the pre-step mapped state,
  including helper actions and any `choose` inside the action) and the assertion
  is false for that call. Forms of the action that the module's `step` block
  never calls do not count.

```talia fragment
# cell.tal, under inst c = cell() maps { n = x }
pub action go(k: Int) {
  require n == 0 && k in 1..2
  assert not_two { k != 2 } # fails only if some concrete step fits go(2)
  next { n' = 1 }
}

step {
  choose {
    choose k in 1..2 { go(k) }
    next {}
  }
}
```

The concrete change from 0 to 1 fits two calls. The assertion must pass for
both, even though they make the same update.

```text
             ┌─ go(1)   passes
x = 0 → 1 ───┤
             └─ go(2)   fails not_two
```

If `cell.tal` uses `step { go(1) }`, the second call is impossible and
`c.not_two` holds. When the assertion fails, look below the concrete step
in the trace. A parameter appears as `fits c.go(2)`. A `choose` binding inside
the action appears as `fits c.go, k = 2`.

When a module maps to itself through the identity mapping, its assertion job normally gives the same
verdict as a plain instance. Two cases differ.

- A `require` that can fail follows the assertion. The plain instance fails,
  because its path reaches the assertion, but under `maps` no step fits the
  call, so the job holds: `require n == 0`, `assert not_two { k != 2 }`,
  `require k != 2`, `next { n' = 1 }`.
- This model calls the action with fewer values than the module's own `step`
  block does, and one step fits two calls. In the example above, if this model
  calls only `go(1)`, the plain instance holds, and the mapped job fails at
  `go(2)`, because the step also fits the module's call `go(2)`.

**Assertions further down the path.** An assertion of an instance inside the
mapped module is a job too, at any depth and for any mix of plain, mapped and
indexed instances. The job name is the dotted path to the assertion. For each failure, the report
adds `[i]` at every indexed level and shows the matching call on that path in the `fits ...` trace
line.

| Path to the assertion | Which calls count, and how the step is read | Job, then a failure |
| --- | --- | --- |
| a plain instance inside the mapped module: `inst d = sub()` in `cell.tal`, called as `d.go(k)` in its `step` block | the calls of the mapped module's `step` block. A plain instance on the path adds its name to the job and its calls to the path | `c.d.ok`; `fits c.d.go(2)` |
| a mapped instance inside the mapped module: `inst e = sub() maps { m = n }` in `cell.tal` | the calls that the `step` block of the innermost mapped module (`sub.tal`) makes, through its plain instances. The step of this model is read through all the mappings on the path, composed (`m = n = x`), and it does not have to fit a step of `cell.tal` (`cell.tal` may never change `n`). A step invariant of `e` is also read through both mappings | `c.e.ok`; `fits c.e.go(2)` |
| indexed instances on the path | as above, for each index | `cs.ds.ok`; `cs[1].ds[1].ok`, `fits cs[1].ds[1].go(2)` |

More names that follow the rule:

| Instances | Job | A failure |
| --- | --- | --- |
| indexed plain `ds` inside mapped `c` | `c.ds.ok` | `c.ds[1].ok`, `fits c.ds[1].go(2)` |
| plain `d` inside indexed mapped `cs` | `cs.d.ok` | `cs[1].d.ok`, `fits cs[1].d.go(2)` |
| plain `o` around indexed mapped `cs` holding `d` | `o.cs.d.ok` | `o.cs[1].d.ok`, `fits o.cs[1].d.go(2)` |
| mapped `e` inside indexed mapped `cs` | `cs.e.ok` | `cs[1].e.ok`, `fits cs[1].e.go(2)` |
| three mapped levels `c`, `e`, `f` | `c.e.f.ok` | `fits c.e.f.go(2)` |
| plain `o` around mapped `c` that holds mapped `e` | `o.c.e.ok` | `fits o.c.e.go(2)` |
| indexed instances `a` and `s` on the path `a.b.s` | `a.b.s.ok` | `a[1].b.s[1].ok`, `fits a[1].b.s[1].go(2)` |

A mapping key can contain only one dot. You can map the state of a direct plain instance, but
the compiler rejects a path through a second plain instance.

```talia fragment
# accepted: cell.tal holds inst b = sub(); sub.tal has state m
inst a = cell() maps {
  n = x
  b.m = y # one dot: the state of the plain instance b
}
# refused: if sub.tal also holds inst s = leaf() with state v, then b.s.v needs a
# key with two dots, which a mapping cannot have
```

```text
mapped instance a must map state b.s.v; write b.s.v = <expression>
```
