---
name: talia-audit
description: "Find concurrency and ordering bugs in existing code by writing a small Talia model (*.tal) of it and checking every order of its steps. Use when the user asks to audit, review or find bugs in code where two actors or two runs of one handler can interleave: a status enum or a cluster of boolean flags that form a state machine, a database read-modify-write outside a transaction, an await or a network call between a check and an act, retries, webhook or outbox handlers, idempotency keys, locks and leases, cache invalidation, checkouts and sagas. Include cancellation or timeouts during setup, retries and worker shutdown, even with a single worker."
---

# Talia audit of existing code

A model of code is your reading of the code, not the code. A `Holds` from the
checker is a fact about the model. It says that the code has no such bug only as
far as each action of the model does what its line of code does, only for the
sizes of the model (in the example below: 2 requests and 1 unit), and only for the
failures that the model has as actions. So every action and every `require` of the
model names the line of code that it stands for, and the person can check the
reading line by line. To try a larger size, widen the sets of the model (3
requests, 2 units) and check again; a `Holds` at that size is still a fact about
that size only, not about every number of requests.

If `talia` is missing from PATH, stop and tell the person before installing
anything: give them `curl -fsSL https://talia.run/install | sh` (macOS Apple
Silicon or Linux x86-64/ARM64, glibc 2.31+) or point to the `talia` skill's
offline install guide (`references/docs/reference/install.md`) for source
builds and `talia doctor`. Copy
[the reservation model](models/reserve.tal) to a working file. Keep one
`init` for initial values and one `step` that uses `choose` to try every
request and enabled action. Inside `next`, bare names read old values and
primed targets change together. Omitted state persists. Check the rule as an
`invariant` and use `reach` to show the disputed path can actually occur.

```sh
talia fmt --write audit.tal
talia validate audit.tal
talia check audit.tal --json --exact --deterministic
```

Read `stopped` and every selected job's `actual`, `expected`, `matched`,
`trace` and `error`. Exit 0 can include an expected counterexample. On exit 1
separate findings from errors or incomplete searches. Inspect stderr on exit 2
and treat exit 130 as interrupted. Keep decided jobs and mark missing results
unknown. Report the command, bounds, assumptions, code locations and trace.

For a reusable audit, you can start with a short scope note. Record the revision,
entry point, route taken, rule, atomic steps and excluded paths. Mark an unknown
route explicitly and revisit the mapping when batching, ownership, publication
order or cancellation changes.

## 1. Find the state machine and the places where runs interleave

Read the code for:

- a status field with named values, or several Boolean flags that together form
  one status (`is_loading`, `is_retrying`, `has_error`);
- a read of shared data, a decision on it, and a write, in separate statements:
  a database read and update outside one transaction or one conditional statement;
- an `await`, a database round trip, a remote call or a message send between a
  check and the act that depends on it;
- retries, webhook and outbox handlers, idempotency keys, locks and leases, caches.

## 2. Cut the code into actions at each place where another run can step in

Each `await`, database round trip, remote call, lock release or message send ends
one action. Combine statements only if a failure, partial publication or
external request between them cannot affect the rule.
Reason: the checker tries every order of actions, so it finds a bug between two
statements only when they are two actions.

Model the failures of the outside world as more actions: a crash in the middle of
a handler, a message delivered twice or out of order, a lease that expires.
Use `env action` for these faults and
external inputs and leave them outside fairness. Marking a system action
`env` can hide starvation by removing it from its process group. Schedule
external actions explicitly in `step`. Compare progress without fairness
before adding `fair` for continuous or `strong fair` for repeated enabledness.

## 3. Write the smallest model that has the bug

Leave out SQL, HTTP and payloads. Keep the values that a decision reads. Start
with 2 of each actor. Above each `action` and each `require`, write the place in
the code as a comment `# FILE:LINE`. Reason: the person checks your reading of each
line, and the trace can be read back as code.

Now walk the code back to the model. For every fact the model assumes,
find the code that establishes it. Follow each relevant entry point through
setup, retries, publication and worker shutdown. Where an operation is
atomic only in the model, add an interleaving, cite a concrete test or
state the exclusion in the report, alongside the limits of the model.

| Code path | Assumption | Check |
| --- | --- | --- |
| Setup and repeated work | A worker observes a pending stop | Request cancellation before the first output and during duplicate-only work. Count attempts even when nothing is admitted. |
| Publication and shutdown | A completed result survives interruption | Stop immediately before and after publication. Check what the caller can read after workers join. |
| Preview or retry | The same deadline reaches the worker | Trace the argument from each entry point to the code that checks it. |

## 4. Check the counterexample against the code

A counterexample is a candidate, not yet a bug. Walk each of its steps against the
code: the order of the statements inside one request, the places where the actions
are cut (only at real interleaving points), the ranges of the values, and whether
each `env` failure can really happen. A step that the code cannot take is a fault of
the model: repair the model, and cite the line of code that forbids the step, as a
`require` must. Never add a `require` that no line of code gives. Reason: such a
`require` removes the bug from the model and not from the code, and the checker then
says `Holds` about a model that the code does not follow.

Only when every step of the trace maps to lines of code, report it, as a trace with
those lines. Until the test of step 5 or the person confirms it, write "the model
shows", not "the code has".

## 5. Bring the result back to the code

Write the shortest counterexample as steps of the code: for each step of the
trace, the request, the line of code and the value that it reads or writes. Turn
it into a test or a bug report that the person can run. Check a proposed fix in the
model before you propose it: change the actions that the fix changes, keep the
property, and check again.

In a disposable copy, weaken a guard or change the order of two effects.
Name the scenario, spec, property and predicted violation first. Compare the
same job at the same bounds with the original. Read `actual` even on exit 0.

| Finding | What to report |
| --- | --- |
| Detected | The original gives the intended result and the shortest distinguishing trace you found links the changed decision to the predicted violation. Count a deadlock only if predicted. |
| Survived | The changed behavior ran and the named job finished without catching it at these bounds. Revisit the rule. |
| Inconclusive | The change was unreachable or equivalent at this size. Try a witness or compare both copies at another size. |
| No evidence | A wrong, missing or skipped job, missing fixture, load error, unrelated failure or timeout left no target verdict. Keep the diagnostics. |

Removing a phase guard can produce an order the program cannot execute. Use
that trace to assess the property and exclude it from production findings.
For a cancellation claim, test or describe how to request a stop just after
a poll, feed only duplicates and check the attempt count and recorded reason.
Repeat before the first output. An external watchdog can terminate a stuck
test without the worker ever observing the request.

When using `talia mcp`, call `open` with the model path, `check`, `page` (so
the person can open the workbench URL), `select_trace` with the check name
(`job`, plus scalar `scenario` when needed), and `focus_step` with the step
index (`0` for the initial state). Check MCP `isError` first and parse
`content[0].text`.

## The example

`models/reserve.py` reserves the last unit of an item for an order. The function
`reserve` reads the stock (line 9), checks the value it read (line 13, a local test),
writes the stock back (line 15) and records the reservation (line 20): three
database round trips. The function `reserve_fixed` takes the unit with one
conditional update (line 30).

`models/reserve.tal` is the model of `reserve` with 2 requests and 1 unit. Each
round trip is one action, and each names its line. The local branch on line 13
reads the saved `stock` value from line 9, so grouping it into `read_stock` is
valid even though another request can still interleave while line 9 is awaited.
Distinguish phase guards (`phase[r] == Start`, modeling where request `r` is in
the handler) from application guards (`stock >= 1`):

```talia fragment
# reserve.py:9
action read_stock(r) {
  require phase[r] == Start
  next {
    seen'[r] = stock
    # reserve.py:13
    phase'[r] = if stock >= 1 { Read } else { Done }
  }
}
```

`models/reserve-fixed.tal` is the model of `reserve_fixed`: the check and the
write are one action, because the database does them in one statement:

```talia fragment
# reserve.py:30
action take(r) {
  require phase[r] == Start
  next {
    # reserve.py:31
    if stock >= 1 {
      stock'    = stock - 1
      phase'[r] = Taken
    } else {
      phase'[r] = Done
    }
  }
}
```

Each `talia check` exits 0 with these results:

| Model | Property | Result |
| --- | --- | --- |
| `reserve.tal` | `no_oversell` | `Counterexample`, as its `expect` says |
| `reserve-fixed.tal` | `no_oversell` | `Holds` |

`talia check models/reserve.tal --deterministic` gives this trace. Read back as
code, it is the bug:

| Step | Action | Line of code | What happens |
| --- | --- | --- | --- |
| 1 | `read_stock(1)` | `reserve.py:9` | Request 1 reads stock 1. |
| 2 | `read_stock(2)` | `reserve.py:9` | Request 2 reads stock 1. |
| 3 | `write_stock(1)` | `reserve.py:15` | Request 1 writes stock 0. |
| 4 | `record(1)` | `reserve.py:20` | Request 1 records its reservation. |
| 5 | `write_stock(2)` | `reserve.py:15` | Request 2 writes stock 0, from the stock it read in step 2. |
| 6 | `record(2)` | `reserve.py:20` | Request 2 records a second reservation of the one unit. |

The `Holds` of `reserve-fixed.tal` says that the model of `reserve_fixed`, with 2
requests and 1 unit, never records two reservations of one unit (it checks
overselling only; a crash between decrementing stock and inserting the
reservation row is outside this model). It holds for the code only if the
database runs the conditional update of line 30 as one atomic step, which the
person must confirm for their database.
