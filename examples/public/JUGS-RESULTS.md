# Jugs compiler conformance

The validator compares two ways to write a pour with an independent TLA+ reference.

## Results

| Model | Reachable states | Explicit transitions | Capacity invariant | Four-gallon witness |
| --- | ---: | ---: | --- | --- |
| Normal block-form Jugs | 16 | 74 | Holds | Six steps |
| Equivalent `next(...)` form | 16 | 74 | Holds | Six steps |
| Deliberate six-gallon pouring fault | 20 | 98 | Counterexample after three steps | Five steps in the faulty model |

Each complete generated graph matches its independent TLA+ reference: full state
values, all directed edges, and the single initial state `(0, 0)`. Counts alone
were not used to establish equivalence. Edges include explicit self-loops and
collapse duplicate edges from different actions; action labels are not compared.
Both specs additionally permit global stuttering.

All nine authored jobs matched expectations. Structural checks establish integer
state types; the separately checked capacity invariant bounds the normal model to
five and three gallons. The faulty model intentionally violates that invariant.
The fault graph was explored completely without a capacity constraint or invariant
that would filter states or stop graph collection.

## Solution and negative control

The normal solution, written as `(big, small)`:

```text
(0, 0) → (5, 0) → (2, 3) → (2, 0) → (0, 2) → (5, 2) → (4, 3)
```

The validator checks that both generated and reference witnesses start at an
initial state, follow actual reference edges, end with four gallons, and are
shortest according to an independent graph traversal. It does not require TLC to
choose an identical path when several shortest solutions exist.

The fault changes the small-to-big pouring limit from five to six. The reference
retains its independent destination-and-remainder equations; Talia computes a
transfer amount before updating both variables. The capacity counterexample is:

```text
(0, 0) → (5, 0) → (5, 3) → (6, 2)
```

The faulty model can subsequently reach four gallons in five
steps. That is a witness in the faulty model, not a valid physical solution: it
passes through six gallons in a five-gallon jug. Reachability alone would miss
the broken capacity rule.

This control is separate from `JugsOverflow.tla`, which adds a
six-gallon fill action.

## Run and inspect

```sh
python3 scripts/conformance/validate_jugs.py --out artifacts/jugs-validation
```

Use fresh output directories. The runner compiles readable source fixtures, checks
each property independently, compares reference graphs, verifies witnesses, and
records input hashes. It rejects incomplete runs, unrelated errors, wrong outcomes,
missing edges, changed initial states, and malformed traces.

- [Normal model](drafts/jugs.tal) and [execution spec](drafts/jugs-execution.tal).
- [Call-form fixture](../../tests/fixtures/integration/jugs-call-form.tal).
- [Faulty pouring fixture](../../tests/fixtures/integration/jugs-pour-fault.tal).
- [Original reference](reference/DieHard.tla) and [fault reference](reference/JugsPourFault.tla).
- [Graph/trace regression tests](../../tests/python/test_jugs_graph.py).

## Scope

This establishes checked behavioral equivalence for the fixed five-/three-gallon
case and the specified faulty model. It does not prove arbitrary capacities,
all compiler inputs, eventual solution, or action-label equivalence. The models
have no fairness assumption.

See [source provenance](README.md#source-provenance) for the pinned files and local adaptations.
