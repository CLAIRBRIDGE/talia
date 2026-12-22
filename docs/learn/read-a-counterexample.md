# Read a counterexample

A **counterexample** is a run of the model that breaks a property. Talia prints the run as a
**trace**, starting with the initial state and then showing each action and the values it
changed.

To find the cause of a failure, work backward from the end of the trace. We'll use the output
of `talia check` to find a missing guard in a lock model, then follow the same steps in JSON
and the workbench. For liveness failures and deadlocks, the end of the trace tells you what to
look for instead.

## The model

Two processes share one lock. A process asks for the lock (`request`), goes into
its critical section (`enter`), and comes out again (`leave`). The invariant
`one_in_critical` says that the two processes are never in the critical section
at the same time.

Save this as `lock.tal`:

```talia
type Mode {
  Idle
  Waiting
  Critical
}

const procs = 1..2

state mode[procs]: Mode
state lock_free: Bool

init {
  mode      |-> Idle
  lock_free = True
}

action request(p) {
  require mode[p] == Idle
  next { mode'[p] = Waiting }
}

action enter(p) {
  require mode[p] == Waiting
  next {
    mode'[p]   = Critical
    lock_free' = False
  }
}

action leave(p) {
  require mode[p] == Critical
  next {
    mode'[p]   = Idle
    lock_free' = True
  }
}

step {
  choose p in procs {
    choose {
      request(p)
      enter(p)
      leave(p)
    }
  }
}

invariant one_in_critical {
  !(mode[1] == Critical && mode[2] == Critical)
}
```

## Run the check

Check whether the lock keeps a second process out while the first is inside.

```sh
talia check lock.tal
```

```report
at most 18 states
lock.tal, spec main: 13 states, 26 transitions (native)
✓ types and ranges hold                                   lock.tal:12
✗ one_in_critical: expected Holds, got Counterexample     lock.tal:48
  0 init (lock.tal:12)
     mode: {1: Idle, 2: Idle}
     lock_free: True
  1 request(1) (lock.tal:17)
     mode[1]: Idle → Waiting
  2 enter(1) (lock.tal:22)
     mode[1]: Waiting → Critical
     lock_free: True → False
  3 request(2) (lock.tal:17)
     mode[2]: Idle → Waiting
  4 enter(2) (lock.tal:22)
     mode[2]: Waiting → Critical
  trace replayed: state 0 is an initial state, the 4 steps are steps of the model, and the last state breaks one_in_critical
```

The invariant expected `Holds` and got `Counterexample`, so the command exits with status 1.
The sample omits the fingerprint note that usually follows the trace.

We recorded this run with `--deterministic`. Without that flag, you may see a different trace
of the same minimum length. See [Workers and
determinism](native-exploration.mdx#workers-and-determinism) and
[`talia check`](../reference/cli.md#check).

## Read the report line by line

| Report line | Meaning |
| --- | --- |
| `at most 18 states` | Static bound counted from the declared types, not the number of states reached. |
| `lock.tal, spec main: 13 states, 26 transitions (native)` | File, spec (`main` by default when no spec is declared), distinct states, transitions, and engine. |
| `✓` / `✗` prefix and trailing location | `✓` matched its expectation, `✗` did not. Each line ends with the property declaration location. |
| `types and ranges` | Built-in check confirming every state value stays within its declared type and range. |
| `✗ one_in_critical: expected Holds, got Counterexample` | Invariants expect `Holds` unless the spec says otherwise, and the checker found a violating run. |

Below the failure, `0 init (lock.tal:12)` lists every initial value because step 0 has no
previous state. From then on, each numbered line names an action and gives its declaration
location in parentheses. Underneath, Talia lists only the values that changed as
`path: before → after`. A path such as `mode[2]` identifies one map entry.

The action line tells you which call ran. For example, `request(2)` passes 2 as `p`. An indexed
instance includes its name and index, as in `a[W2].bump(1)`. A choice inside an action is
different. For `action pick { choose k in S { ... } }` the line shows only `pick`. Look in the
changes below it for the chosen value.

The last state is the first one in this run where the invariant is false. After step 4, `mode`
is `{1: Critical, 2: Critical}`. The final `trace replayed:` line confirms that Talia verified
the initial state, checked each transition against the model and confirmed the violation at the
end.

## Why this trace is short

The default native engine searches breadth first, exploring every state one step away
before moving on to states two steps away. No shorter run breaks `one_in_critical`, but
another run could start with `request(2)` before `request(1)` and take just as many
steps.

## Find the step where the rule first breaks

Start with the two `Critical` entries at step 4. To see how the second process got in, find the
last change to `lock_free`. Process 1 took the lock at step 2, setting `lock_free` to `False`.
Process 2 could still request the lock at step 3, but it should have had to wait.

Follow `enter(2)` at step 4 to `lock.tal:22`. Its `require` line checks `mode[p]` alone, so any
waiting process can enter while another process holds the lock.

If a trace describes behavior the design allows, revise the property. Here mutual exclusion is
the point of the lock, so weakening the property would hide the bug. Change `enter` to require
a free lock and run the check again.

```talia fragment
action enter(p) {
  require mode[p] == Waiting && lock_free
  next {
    mode'[p]   = Critical
    lock_free' = False
  }
}
```

```sh
talia check lock.tal
```

```report
at most 18 states
lock.tal, spec main: 8 states, 14 transitions (native)
✓ types and ranges hold     lock.tal:12
✓ one_in_critical holds     lock.tal:48
```

The guard cuts the reachable states from 13 to 8, and `one_in_critical` now holds.

You can keep the weaker design as a regression test. In its spec, write
`expect Counterexample for one_in_critical`. The result line then reads "✓ one_in_critical has
a counterexample". The [tutorial](tutorial.md) shows a spec with `expect`.

## The same trace in JSON

For the next two sections, use the original `lock.tal` with the missing guard so you have a
failing trace to inspect. With `--json`, Talia writes one `talia-check-v1` object. Each entry
in `jobs` contains one result, with the trace steps in `trace.steps`. Extract step 2, where
`enter(1)` takes the lock.

```sh
# jobs[0] is "types and ranges" (property "<structural>"), jobs[1] is one_in_critical
talia check --json --deterministic lock.tal | jq '.jobs[1].trace.steps[2]'
```

```json
{
  "index": 2,
  "initial": false,
  "action": {
    "name": "enter",
    "arguments": [
      {
        "name": "p",
        "value": 1,
        "role": "argument"
      }
    ],
    "source": {
      "file": "lock.tal",
      "line": 22,
      "column": 1,
      "start": 239,
      "end": 245
    },
    "call": "enter(1)"
  },
  "changes": [
    {
      "path": "mode[1]",
      "before": "Waiting",
      "after": "Critical"
    },
    {
      "path": "lock_free",
      "before": true,
      "after": false
    }
  ]
}
```

Each field maps to the text trace: `index` is the step number, `action` is the
action with its arguments and source line, and each entry in `changes` is one
`path: before → after` line. The [JSON formats reference](../reference/report-format.md#talia-check-v1-json)
describes the fields.

## Step through the trace in the workbench

`talia serve` starts the workbench, a local page that draws the model and runs
checks:

```sh
talia serve lock.tal
```

Open the printed address (by default port 4870 on `127.0.0.1`). Press
**Run check** and select the failing property, and the page lists the steps of
its trace. When you click a step, or move between steps with the arrow keys, the
page shows what the selected step changed and marks its action and states on the diagram.
The workbench reloads the model when you save the file. See
[`talia serve`](../reference/cli.md#serve).

`talia view --graph lock.tal` is another way to look at a small model. It prints
every reachable state and every transition, and it marks the states that break
each invariant. See [`talia view`](../reference/cli.md#state-graph).

## Liveness counterexamples

Restore the fixed guard in `lock.tal`. We know the two processes can't enter together, but a
process could still wait forever. To check whether every waiting process eventually enters its
critical section, add this liveness property and two specs.

```talia fragment
temporal waiting_gets_in {
  all p in procs {
    always { mode[p] == Waiting => eventually { mode[p] == Critical } }
  }
}

spec main {}

spec weak {
  fair enter # if enter keeps being possible, it eventually happens
  fair leave
}
```

Compare the endings of the two `waiting_gets_in` traces. The loop marker tells you where the
state stops changing or which steps repeat forever.

```sh
talia check lock.tal
```

```report
at most 36 states
full states, no fingerprints: waiting_gets_in checks liveness, which reads every state again after the search
lock.tal, spec main: 8 states, 14 transitions (native)
✓ types and ranges hold                                   lock.tal:58
✓ one_in_critical holds                                   lock.tal:48
✗ waiting_gets_in: expected Holds, got Counterexample     lock.tal:52
  0 init (lock.tal:12)
     mode: {1: Idle, 2: Idle}
     lock_free: True
  1 request(1) (lock.tal:17)
     mode[1]: Idle → Waiting
  2 request(2) (lock.tal:17)
     mode[2]: Idle → Waiting
  ↺ stutters forever from step 2
  lasso replayed: state 0 is an initial state, the 2 steps are steps of the model, the loop closes at step 2, each fairness condition holds on the loop, and the run breaks waiting_gets_in
  diagnosis: spec main has no fairness; add `spec main { fair X }`

lock.tal, spec weak: 8 states, 14 transitions (native)
✓ types and ranges hold                                   lock.tal:60
✓ one_in_critical holds                                   lock.tal:48
✗ waiting_gets_in: expected Holds, got Counterexample     lock.tal:52
  0 init (lock.tal:12)
     mode: {1: Idle, 2: Idle}
     lock_free: True
  1 request(1) (lock.tal:17)
     mode[1]: Idle → Waiting
  2 request(2) (lock.tal:17)
     mode[2]: Idle → Waiting
  3 enter(2) (lock.tal:22)
     mode[2]: Waiting → Critical
     lock_free: True → False
  4 leave(2) (lock.tal:30)
     mode[2]: Critical → Idle
     lock_free: False → True
  5 request(2) (lock.tal:17)
     mode[2]: Idle → Waiting
  6 enter(2) (lock.tal:22)
     mode[2]: Waiting → Critical
     lock_free: True → False
  7 leave(2) (lock.tal:30)
     mode[2]: Critical → Idle
     lock_free: False → True
  8 request(2) (lock.tal:17)
     mode[2]: Idle → Waiting
  ↺ loops to step 2
  lasso replayed: state 0 is an initial state, the 8 steps are steps of the model, the loop closes at step 2, each fairness condition holds on the loop, and the run breaks waiting_gets_in
  diagnosis: the repeating loop takes enter(2), leave(2), request(2)
  diagnosis: enter(1) is enabled infinitely often but not continuously and never happens; only strong fair enter would rule this run out
```

The second line of the report says that this run keeps full states and no
fingerprints, because a liveness check reads every state again after the
search. The [tutorial](tutorial.md#5-check-it) shows the same line, and
[fingerprints](native-exploration.mdx#fingerprints-and---exact) explains what
fingerprints are.

Each counterexample is a *lasso*, a path from an initial state followed by a loop that repeats
forever. As with `trace replayed:` for a finite trace, `lasso replayed:` confirms that Talia
ran the lasso again on the model.

Under `main`, `↺ stutters forever from step 2` marks a loop over one unchanged state. Both
processes wait forever. The `diagnosis:` line points out that the spec assumes no fairness.

Under `weak`, `↺ loops to step 2` means the last state equals the state after step 2. Steps 3
through 8 repeat forever. Process 2 keeps cycling while process 1 waits. The `diagnosis:` lines
name the actions in the loop and explain why `enter(1)` never runs. It gets repeated chances,
but each chance ends. Weak fairness applies only if it stays enabled. The final line names the
clause that would exclude this loop.

<!-- figure:LassoAnatomyFigure -->

The [fairness guide](fairness.mdx) explains why a run may stutter, and how to
choose between weak and strong fairness.

## Deadlocks

A deadlock trace reads like an invariant trace, under the header "deadlock: no
action is enabled in the last state" (on TLC, under a line saying "got
Deadlock"). No action is enabled in the state after the last step, so to find
the bug, check why each action is disabled there. Work backward to the step that
disabled the last available action. Check whether it omitted an update.

For example, in the lift model of [States and actions](states-and-actions.mdx#deadlock),
the trace ends after `power_cut`. Every lift action has `require powered`, and
`powered` is now `False`, so no action is enabled. The model is missing a step
that brings the power back. See
[Deadlock](states-and-actions.mdx#deadlock) for what a deadlock is and when to
write `allow Deadlock`.

## See also

- [Your first Talia model](tutorial.md): a full model, a counterexample and a
  fix.
- [Fairness](fairness.mdx): weak and strong fairness, and why a liveness
  property needs them.
- [Command-line reference](../reference/cli.md): `talia check`, its text report
  and the `talia-check-v1` JSON.
- [Bound and check reports](../reference/report-format.md).
- [Runtime semantics](../reference/semantics.md): what each engine checks for
  temporal properties.
