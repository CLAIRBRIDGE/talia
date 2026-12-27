---
name: talia
description: Write, check and repair Talia models (*.tal), answer Talia installation, CLI, MCP, LSP, project, and language questions from bundled offline docs, and report each result by its exact name from the checker. Use when a design depends on the order of events (concurrency, retries, crashes, messages, timeouts, a state machine with more than one actor), when the user asks to install, configure, or use Talia, when the user asks to model, specify, verify or model-check a design, when a *.tal file must be edited (also one that `talia import` wrote), or when `talia check` reports a failure on a *.tal file. For a TLA+ file (*.tla), tell the person that import is experimental, and ask before you use it.
---

# Talia

A person reviews the model, so the model must stay readable, and the report must
claim only what the checker decided.

Start with a model in `models/` or a [worked pattern](references/patterns.md).
Use the local [language guide](references/language.md) for syntax, builtins,
processes and refinement. The [CLI and limits guide](references/cli-and-limits.md)
covers commands, reports and engine choices. Use [tuning](references/tuning.md)
when a search is slow or runs out of memory. A comment starts with `#`.
The operator `//` means floor division.

If `talia` is not on PATH, stop and tell the person before installing anything.
Give them the installer (`curl -fsSL https://talia.run/install | sh`, for macOS
Apple Silicon or Linux x86-64/ARM64 with glibc 2.31+) and point to
[the offline install guide](references/docs/reference/install.md) for source
builds, manual archives, `talia doctor`, and optional tools. Never install
`talia` without asking first.

### Offline documentation

The full Talia Learn and Reference documentation is bundled locally under
`references/docs/`. Search or read these files offline instead of fetching from
the web whenever you need details beyond the short guides above:

| Need | Bundled doc |
| --- | --- |
| Install, `talia upgrade`, source build, `talia doctor`, `talia setup`, troubleshooting | [references/docs/reference/install.md](references/docs/reference/install.md) |
| Agent setup, `talia mcp` and `talia serve` HTTP `/mcp` client configs (Claude Code, Cursor, Codex) | [references/docs/learn/set-up-your-agent.md](references/docs/learn/set-up-your-agent.md) |
| Editor LSP setup, `talia.toml` projects and git dependencies | [references/docs/learn/set-up-your-editor.md](references/docs/learn/set-up-your-editor.md), [references/docs/learn/projects-and-dependencies.md](references/docs/learn/projects-and-dependencies.md) |
| Complete CLI subcommands and `talia check` flags | [references/docs/reference/cli.md](references/docs/reference/cli.md), [references/docs/reference/check-options.md](references/docs/reference/check-options.md) |
| Full language spec, builtins, grammar, functions and types | [references/docs/reference/language.md](references/docs/reference/language.md), [references/docs/reference/builtins.md](references/docs/reference/builtins.md), [references/docs/reference/grammar.md](references/docs/reference/grammar.md), [references/docs/reference/functions-and-types.md](references/docs/reference/functions-and-types.md) |
| Modules, refinement, standard libraries, formal semantics | [references/docs/reference/modules-and-refinement.md](references/docs/reference/modules-and-refinement.md), [references/docs/reference/libraries.md](references/docs/reference/libraries.md), [references/docs/reference/semantics.md](references/docs/reference/semantics.md) |
| JSON report schema, known limits, optimizations, certification | [references/docs/reference/report-format.md](references/docs/reference/report-format.md), [references/docs/reference/known-limits.md](references/docs/reference/known-limits.md), [references/docs/reference/optimizations.md](references/docs/reference/optimizations.md), [references/docs/reference/certification.md](references/docs/reference/certification.md) |
| Migrating from TLA+ or Quint, experimental `.tla` import, workbench | [references/docs/learn/migrate.mdx](references/docs/learn/migrate.mdx), [references/docs/reference/tla-import.md](references/docs/reference/tla-import.md), [references/docs/learn/use-the-workbench.mdx](references/docs/learn/use-the-workbench.mdx) |

## 1. Decide whether to model

```
Does the behavior depend on the order of events?
(two actors, a retry, a crash, a message, a timeout, a stop during setup)
├── No  → Do not model. Write a test.
└── Yes
    ├── A TLA+ spec (a .tla file) exists → tell the person that import is experimental, and ask before you use it.
    └── No spec exists → section 2.
```

Even a single worker can receive a cancellation request during a synchronous
call. Model the order of the request and the points where the worker can observe
it. For a question about elapsed time alone, use an instrumented test.

Reason for the TLA+ branch: the importer is experimental, and its results are not
covered by the guarantees of v0.7.0.

## 2. Write the model, in this order

1. **Write the rules as numbered sentences in `#` comments at the top of the
   `.tal` file.** Above each property, write the number of the sentence that it
   checks, in a `#` comment. Reason: the person reviews the sentences, so a
   property with no sentence checks a rule that the person never asked for.
2. **Declare one `type` with a named case for each status.** Never use an `Int` or a
   string for a status. Reason: the checker prints the case names in each trace,
   and Talia checks that each value has its type. A model with no status, such as
   `models/library.tal`, needs no `type`. It can use a counter `0..2` or a `Bool`.
3. **Put each range in the declaration** (`state count[workers]: 0..9`). Never write
   a `TypeOK` invariant. Reason: Talia checks every declared type and range in its
   own job, `types and ranges` (`<structural>` in JSON). A hand-written copy can
   disagree with the declarations.
4. **Declare one `param` for each size, and one `scenario` that sets it to 2.**
   Never set a size above 3 before `talia check` has run at sizes 2 and 3. Reason:
   each added instance multiplies the state count, and most ordering faults show
   with 2 or 3 instances.
5. **Write one `action` for each event of the real system.** The condition goes in
   `require`. The change goes in `next`. A state variable that `next` does not
   name keeps its value, so never write "unchanged" lines.
6. **Mark each action that a party outside the checked system performs `env`**
   (the warehouse in `models/orders.tal`, a network, a clock). Reason: Talia warns
   when a spec assumes that an `env` action is fair, and that warning tells the
   person about the assumption (section 5).
7. **Choose the property kind from the sentence:**

   | The sentence says | Write |
   | --- | --- |
   | "X is never true", "X is always true" | `invariant` |
   | "No step changes X by more than ..." | `invariant` that reads `x'` |
   | "Each time this event happens, X is true" | `assert` inside the action |
   | "X eventually happens", "X does not stay forever" | `temporal` |
   | "The system can get to X" | `reach` |

8. **Add one `reach` for each state that a rule sentence names.** Reason: a `require`
   that is too strong can block an action that the real system has. The checker
   then never visits the states after that action, and an invariant can hold only
   because the checker never visited them. A `reach` with a witness proves that the
   model gets to the state.

Can a real attempt leave every value you record unchanged? Try a repeated key,
a rejected candidate or an empty batch. Track attempts separately from admissions
and published results. Ask for a witness that reaches the risky order, as in
[pattern 6](references/patterns.md#6-work-that-produces-nothing)
([scanner model](references/models/cancel-poll.tal)). For a conditional rule,
witness its premise too. In [the library model](models/library.tal), nobody
can wait in the two-member scenario. The [compare-and-set model](references/models/compare-and-set.tal)
shows how to check that workers can actually finish, even after a retry.

### The forms that a model needs

All of these are in `models/library.tal`, a lending library with 2 copies.

```
state free: 0..2                # one value. init: free = 2     update: free' = free - 1
state held[members]: Bool       # one value for each member. init: held |-> False
                                #   update: held'[m] = True
state line: List(Int)           # a list. init: line = []
```

- **A FIFO queue is a `List`.** `list.append(line, m)` adds at the end, `line.size` is
  the length, `list.contains(line, m)` and `list.is_empty(line)` test it,
  `list.first(line)` is the head, `list.rest(line)` is the list without the head.
  Indexes start at 0. A call of `list.first` or `list.rest` on an empty list stops
  the job with a `ToolError` (`list.first requires a non-empty list`, at the call),
  so test `list.is_empty(line)` first. Never build a queue from numbered slots.
  Reason: the number of slots fixes the longest possible line, and each action that
  removes the head must shift every slot.
- **A count over a set** is `{m in members | held[m]}.size`.
  `free + {m in members | held[m]}.size == 2` is the invariant "copies add up".
- **An action parameter.** The `step` binds the parameter of each action. Each
  choice of a `choose` goes on its own line (from `models/library.tal`):

  ```talia fragment
  step {
    choose m in members {
      choose {
        borrow(m)
        join(m)
        return_copy(m)
      }
    }
  }
  ```

  The action is declared as `action borrow(m) { ... }`. `members` is a finite
  constant set. A model needs one `step` and one `init`. Without them the load
  fails with `the input bundle requires one init and one step` (exit 2).
- **A condition inside an action.** Inside `next`, an `if` around writes gives one
  action a different change in each case, so the model needs fewer actions. Each
  write goes on its own line (from `models/library.tal`):

  ```talia fragment
  action return_copy(m) {
    require held[m]
    next {
      held'[m] = False
      if list.is_empty(line) {
        free' = free + 1
      } else {
        held'[list.first(line)] = True
        line' = list.rest(line)
      }
    }
  }
  ```

  Two writes to the same target on one path are a load error, also when both
  writes are in one branch of an `if` (`overlapping updates to held; first write
  at FILE:43:5`, exit 2). Writes to `held'[m]` and `held'[list.first(line)]` are
  different targets and are fine.
- **Boolean operators:** `!`, `&&`, `||`, `=>`, `<=>`, `==`, `!=`. A `reach` body is
  a Boolean expression over one state, with no prime:
  `reach full_with_waiter { free == 0 && line.size >= 1 }`.
- **Specs and scenarios.** A file has any number of `spec` and `scenario` blocks.
  `run a, b` lists scenarios, and several specs can run one scenario. A spec has any
  number of `expect OUTCOME for p, q` lines. An `expect` applies to every scenario
  that the spec runs, so a property whose result depends on the size needs its own
  spec for each size.

## 3. The check loop

After each edit, format the edited file and validate/check the entry file:

```sh
talia fmt --write EDITED.tal
talia validate ENTRY.tal
talia check --json ENTRY.tal
```

First check whether the checker returned a report. If none arrived, preserve
the command, input, diagnostics and any external termination record. Record the
last observed phase or mark it unknown. An unresponsive run supplies no
`Timeout` verdict. Investigate before repeating it.

```
Exit code
├── 2   → Usually no check ran (source/load/argument error), or `--graph-dir`
│         failed to write after checking. Read stderr/message and fix the
│         source, command, or output path.
├── 1   → A job did not match, a runtime error ended the run, a conditional
│         view blocked a pass, or the search stopped (`stopped` names the stop,
│         and decided jobs can still have `matched: true`). Skip jobs with
│         `reason: "not selected"`; read each remaining job with `matched` not
│         true, or with `incomplete` / `error`. Go to section 4.
├── 130 → Ctrl-C or SIGTERM ended the check. The report is partial. Each job
│         that did not finish is `ToolError` ("native exploration interrupted
│         by Ctrl-C") or `NotChecked`, and neither is a verdict. Keep any decided jobs.
└── 0   → Every selected job matched its expected outcome, or is a bounded job
          with `matched` null (section 8). Go to section 6 before you report.
```

Exit 0 does not mean "everything holds". Read `actual` in each job. A job matches
when its result is its expected outcome. The expected outcome is the outcome of its
`expect` clause. Without one, it is `Holds`, or `Witness` for a `reach`.

Decide from the JSON fields `stopped`, `actual`, `matched`, `error`, `reason`,
and `incomplete` of each job. Preserve the original command's exact flags,
filters, engine, and bounds if you also run text output for human-readable
`diagnosis`, `symmetry`, or `depends_on` lines (never drop filters or bounds
into an unqualified rerun that changes what was checked). Note that
`--stop-at-first` only stops native exploration early on a counterexample,
disallowed deadlock, or reach witness.

## 4. A job did not match

Read `actual` of the job, then take one branch.

```
Counterexample
└── Read the trace. Can the real system do each step?
    ├── Yes (every step maps to the design or code)
    │     → Stop editing the model. Report the trace as a candidate defect
    │       until confirmed or reproduced against the implementation.
    └── No, step N cannot happen
        ├── You can name what prevents it in the real system, such as a lock or
        │   a check. When code exists, give its file and line.
        │     → Add exactly that as a `require`. Check again.
        └── You cannot name what prevents it → Keep the trace as an unconfirmed
            candidate and ask the person whether the real system blocks step N.

Counterexample of a `temporal`, and the trace ends with "stutters forever"
└── Section 5.

Unreachable (the job expected Witness)
└── A `require` is too strong, or `init` is wrong. Add a `reach` for each state
    on the way to the target, and repair the first one that is unreachable.
    Write `expect Unreachable` only when a rule sentence says that the state must
    never occur, or when the state of the `reach` needs more instances than the
    small scenario has. Then put it in a spec of its own for that scenario, with a
    `#` comment that names the size. Example: `full_with_waiter` needs 3 members.
    At 2 members the spec `two` has `expect Unreachable for full_with_waiter`.

Deadlock
└── Can the real system reach this deadlocked state?
    ├── Yes, and it is an unintended stall → Report the deadlock trace as a
    │   candidate defect.
    ├── Yes, and it is an expected terminal state (for example every order
    │   shipped or cancelled) → Before adding `allow Deadlock`, add an invariant
    │   or check that EVERY deadlocked/terminal state satisfies your completion
    │   condition (`!enabled step => all_done`), because `allow Deadlock`
    │   suppresses unexpected deadlocks too.
    └── No → Name the event of the real system that can happen in the last state.
              Add its action, or repair the `require` that blocks it.

ToolError
├── The message starts with "reached unreachable:" → Section 10.
├── The message starts with "Talia FILE:LINE:COL:" → The model has a runtime
│   error, such as a key outside a map, a false `assume`, a value outside its
│   declared range or an `update` argument (section 10). Repair the model.
└── Any other message (a tool or a jar not found, Java, Z3, Apalache, "memory
    limit") → Not a fault of the model. Report the message to the person.

Timeout, NotChecked, NotRun, any result with `incomplete` or conditional view
└── This is not a verdict. Never report it as a result of the property. Inspect
    `stopped` and the reason for each selected job. Raise a limit only if the
    report names it as exhausted. Keep results already decided. If the job
    still stops, follow section 8 (try `references/tuning.md` before shrinking
    the model).
    Exception: a counterexample or a witness that the search found before the
    stop is still a verdict, for an `invariant`, a `reach` and a `temporal` of the
    form `always { body }` where `body` reads one state (no `eventually`, no
    prime, no action name). The report says "the search stopped at the timeout;
    this result is what it found before the stop".
```

Five edits are forbidden. Each one makes the check pass while the fault stays
in the design:

- Never weaken or delete a property to make it hold.
- Never change an `expect` clause to match a result that surprised you.
- Never add a `require` that the real system does not have.
- Never read specification-only history (ghost) state inside an action's `require`
  or `next` logic. If a variable exists only so an `invariant`, `temporal`, or
  `reach` can remember what happened, the real system does not have it; model
  the concrete state the system actually stores (for example a tombstone or
  version token) instead of branching on the history variable.
- Never bury a fix behind a feature-flag parameter, dual side-by-side state, or
  dead branch inside a broken model. Write the fixed behavior directly, and
  check that every action and `if`/`else` branch in the fix can actually execute
  (add a `reach` witness if needed).

## 5. Fairness

Use this section when a `temporal` property fails and the report says
`diagnosis: spec main has no fairness`.

```
Who performs the action that would make progress?
├── The system (a worker, a retry job)
│     → Add a second spec with `fair ACTION`.
│       Keep `main` with no fairness and `expect Counterexample for PROPERTY`.
└── An outside party (an `env` action)
      → Do not make it fair so that the property holds.
        Report: "PROPERTY holds only if OUTSIDE PARTY acts."
        The person accepts the assumption → add a spec named for it
        (`spec warehouse_works`), as `models/orders-run.tal` does.
        The person does not accept it → report the property as failing, with the trace.
```

In the example run, the `main` job expects a counterexample, finds one, prints
`✓ paid_orders_leave_paid has a counterexample`, and the run exits 0. That line
means "the expectation matched". It does not mean "the property holds". If you
copy `orders-run.tal` to `orders-bad.tal` and add `fair ship` to `main` at line 5,
the job prints `✗ paid_orders_leave_paid: expected Counterexample, got Holds`, then
`holds only because of fair ship (fair to each order separately), orders-bad.tal:5`,
and the run exits 1. The `expect` line and the `fair` clause now disagree. Ask the
person whether the real system does what the `fair` clause assumes. Never edit the
`expect` to make the run pass.

Reason: fairness is an assumption about the world. `fair ship` removes the runs in
which the warehouse never ships, and those runs are the failure that the property
must find. With two specs the checker reports both results, and the name of the
second spec states the assumption to a reviewer.

`fair ACTION` on an action with a parameter is fair to each instance separately:
`fair return_copy` in the library makes every member's return fair, and the report
says `holds only because of fair return_copy (fair to each m separately)`. The step
must choose the parameter from a constant set, as `members`. Reason: the checker
takes the instances from the `choose` domains of the step, and a domain that reads
state is a compile error. `fair return_copy(1)` makes only member 1 fair. Then
members 2 and 3 can keep their copies forever, and the check reports it:
`diagnosis: return_copy(2) stays enabled from step 4 and never happens; fair
return_copy would rule this run out`. Talia gives no warning for a `fair` clause
on an action that is not `env`. Copy the clause into your report anyway.

Use `strong fair ACTION` only when the action is enabled again and again but not
continuously. Write that reason in a `#` comment next to the clause. Reason: weak
`fair` rules out only a run in which the action stays enabled and never happens.
Copy the line `holds only because of strong fair ACTION (...)` into the report too.

## 6. Before you report "holds"

Do all five, in this order.

1. Weaken each `require` in a separate disposable copy. For a protocol, also
   try one change to an effect or its order, such as acknowledging before a
   flush. Before each change, name the scenario, spec, property, predicted
   violation and event that exposes it. Keep the selection, bounds, property
   and expectations fixed across the original and the mutant.

   | Finding | Evidence from the named job |
   | --- | --- |
   | Detected | The original gives the intended result and the mutant's trace shows the changed decision causing the predicted violation. Give the shortest distinguishing trace you found. Count a deadlock only if predicted. |
   | Survived | The changed behavior ran and the job completed without detecting it at these bounds. Check whether the rule covers that behavior. |
   | Inconclusive | The changed branch was unreachable or equivalent at this size. Add a witness or adjust the scenario and check both copies again. |
   | No evidence | The job was missing or wrong, the engine skipped it, or a missing fixture, load failure, unrelated error or timeout left no target verdict. Preserve the diagnostics. |

   Read `actual` and the trace even on exit 0. An expected counterexample can
   match, and different state counts alone cannot show which rule caught a fault.

2. **Check one size larger.** Run size 2, then size 3. Record both state counts.
   The results differ → write a spec for each size (section 2, "Specs and
   scenarios"). If size 3 does not finish, follow section 8.
3. **Copy each assumption and each warning of the report word for word**, such as
   the line `holds only because of fair ship`.
4. **Report each result by its exact name from the checker.** Only these are
   verdicts, and each is a verdict for the checked scenario only:

   | Result | Say |
   | --- | --- |
   | `Holds` | "holds at size N" |
   | `Counterexample` | "fails. The trace is ..." |
   | `Witness` | "reachable in N steps" |
   | `Unreachable` | "not reachable at size N" |
   | `Deadlock` | "reaches a deadlock at ..." |

   `InductiveHolds` (from `--inductive`) means the invariant holds in `init` and
   is preserved by every single step from any type-valid state (an unbounded
   inductive proof for that scenario's parameters). `NotInductive` means the
   inductive step failed from some type-valid state, which need **not** be
   reachable from `init`. Do not report `NotInductive` as a reachable bug.
   `BoundedHolds`, `BoundedUnreachable` and `NotViolatedInSimulation` are not proofs.
   Report them with these names and their bound. Never write "holds" for them.
5. **Copy the line that starts with `fingerprint mode: observed-size reference calculation` word
   for word.** The native search keeps 128-bit fingerprints of states by default.
   A run with a `temporal` keeps full states and prints `full states, no
   fingerprints: ...` instead. When the person needs a result that no collision can
   affect, run again with `--exact` (full states, more memory), and name `--exact` in the report.

## 7. The report to the person

The report always has these five parts, in this order:

1. The rules that the model states, as the numbered sentences.
2. Each scenario with its sizes and its state count.
3. Each property with its result, by the names of section 6.
4. Each assumption: every `fair` clause, every `allow Deadlock`, every `env`
   action, every warning of the checker.
5. What the check does not cover, always with these two sentences: "The result is
   about the model, not about the code." "The result covers the sizes above and no larger size."

Never write "the design is correct" or "verified". Reason: the check covers the
model at the checked sizes, not the design or the code.

## 8. The check does not finish

Use these steps for a reported limit or a slow run with observable progress.
If the checker gave no report and stopped responding, preserve the evidence
listed in section 3 before trying another run. A later stop leaves completed
jobs intact. Read the partial results as described in section 4.

1. First check `references/tuning.md` for speed/memory flags that never change
   the verdict or state counts.
2. Consider `symmetric SET` only after checking the conditions below.
3. Lower the size in the scenario by 1.
4. Only when steps 1–3 are not enough, add a `constraint`. Reason: a
   constraint changes the model, so its result covers only the states inside it.
5. `--engine symbolic --length N` checks every behavior of up to N steps. It gives
   `BoundedHolds` when no invariant or `temporal` fails within N steps, and
   `BoundedUnreachable` when a `reach` has no witness within N steps. It does not
   check deadlock. The solver is part of the `talia` program.
6. If step 5 reports a `ToolError` or an exhausted limit, try `--simulate K --depth
   D`. It samples K random behaviors of at most D steps and gives
   `NotViolatedInSimulation` for each job with no violation. Reason: a sample can
   miss a behavior, and step 5 misses no behavior of up to N steps.

Neither step 5 nor step 6 is a proof. Against `expect Holds` or `expect Unreachable`,
a bounded job with no violation has `matched` null, and the run exits 0. Against
`expect Counterexample` or `expect Witness` (the default of a `reach`), it prints
`found none to length N`, and the run exits 1. A job with `NotViolatedInSimulation`
never matches an `expect`, so such a run exits 1.

`symmetric SET` (in a `spec`) says that the cases of SET are interchangeable. SET is
a `const` or `param` set of fieldless cases of one `type`. Actions, `init` and
properties must not name a case of SET, and must not use `pick`, `min`, `max`,
`set.to_list` or `list.min` / `list.max` over SET. The compiler refuses `count[A]`
with `symmetric workers: A is named here, and a permutation of workers changes this
expression`. For `functions.fold_set`, check that the result, including the
accumulator, is independent of traversal order.

For symmetry or a view, explain how renaming or merging states preserves initial
states, future transitions, observations and relevant fairness. Compare the same
jobs and a distinguishing path on a tiny unreduced case with a hand-derived
answer, allowing for different state counts and keeping any conditional view
warning even if the two runs agree at that size.

Copy the line of the report such as `symmetry:
orbits (group size 6, 220 orbits)` (3 workers with a counter `0..9`: 220, not 1,000).

`constraint NAME` (in a `spec`) names a Boolean `derived` value. A state where it is
false is checked but not expanded, so the search covers only the states inside the
constraint. Example: with `derived small = all w in workers { count[w] <= 3 }` and
`constraint small`, the invariant `below_five` (`all w in workers { count[w] < 5
}`) prints `✓ below_five holds`, but it has a counterexample in the spec without
the constraint. The report also prints `constraint small: 48 states not expanded`.
Report such a result as "holds inside the constraint NAME", and copy that line.
Keep a spec with no constraint at a smaller size. Reason: only that spec gives a
result about the model without the constraint.

### The check is slow or runs out of memory: switches that change speed only

A slow run or a run that stops at the memory limit may need only a switch that changes speed, memory
or disk and never the verdict: read `references/tuning.md` before you change the model.

## 9. Habits from TLA+ that are wrong in Talia

| TLA+ habit | In Talia |
| --- | --- |
| `CHOOSE x : x \notin S` for "no value" | A named case of a `type`, or `Option(T)` |
| A set of records that each have a `type` field | A message type with constructors, read with `case` |
| `WF_vars(A)` in the spec formula | `fair A` in a `spec`. It means `WF_vars(A /\ Step)` |
| A PlusCal algorithm | A `process` with a stage for each label |

## 10. Runtime errors from `update` arguments and `unreachable`

**`update` arguments.** The checker evaluates each argument of an `update` at the
call, as for a `fn`, also an argument that the body never reads. It checks the
range of a ranged parameter at its argument. A bad argument is a `ToolError` at
the argument, so the job gets no verdict. Example, run on the default engine
(the update body does not read `by`):

```
update bump(by: 0..3) { n' = n + 1 }        # in `action go`: next { bump(n + 7) }
✗ types and ranges: expected Holds, got ToolError
  Talia upd1.tal:14:10: by is outside its declared range
```

When the real system checks the value before the call, add that check as a
`require`. Otherwise change the argument so that it cannot fail. Reason: TLC
(`--engine tlc`) evaluates an argument only where the body reads it and only warns
(`unread_argument`), so the engines can differ on a bad argument that the body ignores.

**`unreachable("text")`** marks a place that no state may reach, for example an
arm of a `case` that the model rules out. The text must be one string literal.
When the checker evaluates it in a reached state, the job ends with a `ToolError`,
never a verdict:

```
Broken -> { unreachable("nothing sets mode to Broken") }
✗ types and ranges: expected Holds, got ToolError
  Talia un2.tal:19:17: reached unreachable: nothing sets mode to Broken
```

Treat it as a finding, because the model reaches a place that its author said it
never reaches. Report the text. Never delete the `unreachable` to make the run pass.

## 11. Show a trace to the person: the workbench and `talia mcp`

`talia serve MODEL.tal` opens the workbench page on `127.0.0.1`: the person sees the
**System overview**, source machines, **Decision flow**, observed **State graph** and
**Refinement** sheets (after a completed native run), runs checks and steps through
traces. Pass `--report FILE` to load a saved `talia-check-v1` JSON report without
re-running checks. `talia serve` also serves the same MCP toolset over Streamable HTTP
at `POST /mcp` on its bound address, while `talia mcp` serves it over stdio with or
without a model on its command line. Set `--root DIR` to the model directory and keep
the page on loopback. See [workbench and MCP](references/cli-and-limits.md#workbench-mcp-and-lsp).

Because a root-only MCP session starts empty and a reused session may still hold
a previous model (and `check` takes no file path), always call
`open({"path": "path/to/entry.tal"})` first and verify the returned index (or
call `model`) before calling `check`. Check MCP `isError` first, then parse
`content[0].text` (a successful tool call can still contain failed jobs or a
top-level `stopped` stop reason).

The tools and their arguments (`?` marks an optional one):

| Tool | Arguments | What it does |
| --- | --- | --- |
| `open` | `path` | Opens a `.tal` file under `--root` as the session model and reloads the page. |
| `model` | | The index of the open model: files, scenarios, checks, states, actions. |
| `check` | `scenario?`, `property?`, `timeout_seconds?`, `exact?`, `max_states?`, `deterministic?` | Runs the checks and gives the `talia-check-v1` JSON report. `scenario` and `property` are arrays of strings; `timeout_seconds` is `1..600`. `max_states` (positive integer) and `deterministic` (Boolean) are native-only: omit both on `--engine tlc` (even `false`). Clock stops can still vary between runs. |
| `page` | | The address of the page. Give it to the person and ask them to open it before view calls. |
| `select_trace` | `job`, `scenario?`, `page?` | Puts the counterexample trace of one job of the last `check` on the page. `scenario` is a single string (e.g. `{"job": "paid_orders_leave_paid", "scenario": "two_orders"}`). Cannot disambiguate two specs sharing the same scenario and property name; read the JSON report directly when ambiguous. |
| `focus_step` | `step`, `page?` | Moves the page to one step of that trace; 0 is the initial state. |
| `views` | | What the page shows, and what can be added to it. |
| `show_view` | `kind`, `state?`, `instance?`, `x?`, `y?`, `page?` | Adds a drawing to the page: `overview`, `decision`, `graph`, `claims`, `refinement` (with `instance`), `machine` (with `state`), `grid` (with axes `x` and `y`), `sequence`, `timeline`, or `matrix`. |
| `focus_view` | `drawing`, `page?` | Zooms the page to one drawing. |
| `arrange_views` | `rows`, `page?` | Lays out the drawings in rows. |
| `tidy_views` | `page?` | Lets the page arrange every drawing by itself again. |
| `hide_view` | `id`, `page?` | Removes a view by its id from `views`. |
| `control_view` | `action`, `kind?`, `name?`, `index?`, `filters?`, `page?` | Drives the open page (`select`, `clear`, `filter`, `step`, `next`, `previous`, `play`, `pause`, `walk`, `take`, `fit`, `run`) and reads back its state. |

Show a trace on the page when the person must follow a counterexample step by step:
`open` the entry file, `check`, `page` (so the person can open the URL), then
`select_trace` and `focus_step` at the step that breaks the rule. Use `show_view`
(such as `overview` or `decision`) and `control_view` to open views, filter decision
paths, or walk steps live on the page. When the person wants to see the model or
follow a trace in the live browser, use `talia-workbench` to arrange and drive the
page. The workbench and `talia mcp` run the native engine and TLC only.

## The example

`models/orders.tal` and `models/orders-run.tal` are the model of the Talia
tutorial, a shop with orders that are paid, shipped or cancelled. `talia check
models/orders-run.tal` exits 0 with these results:

| Spec | Property | Result |
| --- | --- | --- |
| `main` | `refunds_only_cancelled` | `Holds` |
| `main` | `something_ships` | `Witness` |
| `main` | `paid_orders_leave_paid` | `Counterexample`, as its `expect` says |
| `warehouse_works` | `paid_orders_leave_paid` | `Holds`, only because of `fair ship` |

`models/library.tal` is a lending library with 2 copies, a FIFO line (a `List`)
and two scenarios: `three_members`, which the specs `main` and `holders_return`
run, and `two_members`, which the spec `two` runs. A returned copy goes to the
first member of the line. `talia check models/library.tal` exits 0 with these
results. The rows of `two` and `holders_return` give only results that differ from `main`.

| Spec | Property | Result |
| --- | --- | --- |
| `main` | `copies_add_up` | `Holds` |
| `main` | `holder_does_not_wait` | `Holds` |
| `main` | `waiting_gets_copy` | `Counterexample`, as its `expect` says |
| `main` | `full_with_waiter` | `Witness` |
| `two` | `waiting_gets_copy` | `Holds`, because nobody can wait at 2 members |
| `two` | `full_with_waiter` | `Unreachable`, as its `expect` says |
| `holders_return` | `waiting_gets_copy` | `Holds`, only because of `fair return_copy` |
