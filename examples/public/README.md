# Talia examples

Run these commands from the repository root with Talia on your path.

```sh
talia check examples/public/drafts/approvals.tal
talia check examples/public/drafts/jugs-execution.tal
talia check examples/public/drafts/simple-execution.tal
talia check examples/public/drafts/simple-fair.tal
talia check examples/public/drafts/handshake-execution.tal
```

| Model | What to look for |
| --- | --- |
| [Approvals](drafts/approvals.tal) | A four-state example of helper functions, `case` and sets. |
| [Water jugs](drafts/jugs.tal) | Can you measure four gallons with a five-gallon jug and a three-gallon jug? [Follow the shortest solution](JUGS-RESULTS.md). |
| [Simple](SIMPLE-PORT.md) | Each worker publishes a flag and reads its neighbour’s flag. Compare [the ordinary spec](drafts/simple-execution.tal) with [the fair one](drafts/simple-fair.tal) to see why the workers might never finish. |
| [Handshake](drafts/handshake.tal) | [Remove the producer guard](HANDSHAKE-RESULTS.md) and the producer can write twice before the consumer acknowledges the first write. |

The [ports](ports/) directory contains 88 ports from [TLA+ Examples](https://github.com/tlaplus/Examples).
Each `port.json` identifies the upstream model, configuration and local sources.
Where present, `PORT-NOTES.md` explains how the translation handles the original model’s assumptions and limits.

[Compiler comparisons](COMPILER-RESULTS.md) describe how to check generated graphs against
the [TLA+ references](reference/). The [baseline](BASELINE.md) runs those references directly with TLC.

## Source provenance

[sources.json](sources.json) pins raw bytes at upstream revision [`a997ee6813b7c20951311e3658a8579270d9f306`](https://github.com/tlaplus/Examples/commit/a997ee6813b7c20951311e3658a8579270d9f306), with immutable URLs, Git blob IDs and SHA-256. [upstream/LICENSE.md](upstream/LICENSE.md) preserves the MIT notice of `tlaplus/Examples`. The header of a port states other terms where they apply, with license copies in `upstream/`. Local reference adaptations have their own hashes and change descriptions.

Run the offline check against the archive, or add `--online` to compare it with GitHub.

```sh
python3 scripts/conformance/verify_public_sources.py
python3 scripts/conformance/verify_public_sources.py --online --out artifacts/public-provenance.json
```

The offline gate checks archived upstream and adaptation hashes. The online gate also checks the revision tree and compares downloaded raw bytes. Hash checks do not establish semantic equivalence of an adaptation.

| File | Relationship to the public source |
| --- | --- |
| `upstream/DieHard.tla` | Exact raw bytes of `specifications/DieHard/DieHard.tla` at the pinned revision |
| `upstream/Simple.tla` | Exact raw bytes of `specifications/TeachingConcurrency/Simple.tla` at the pinned revision |
| `upstream/TwoPhase.tla` | Exact raw protocol source, including its operator parameters and proof |
| `upstream/HourClock.tla` | Exact raw source, archived for feature inventory only; no executed Talia port is claimed |
| `reference/DieHard.tla` | Exact raw copy of the pinned jug source |
| `reference/Simple.tla` | Executable extract of the ring behavior and invariants; removes the proof-only `TLAPS` import and proof text; writes the last clause of `Inv` as the equivalent `PCorrect` predicate |
| `reference/JugsOverflow.tla` | Local deliberate fault: adds a transition filling the large jug to six gallons |
| `reference/JugsPourFault.tla` | Local deliberate fault: replaces the small-to-big pouring capacity with six |
| `reference/RingReadFirst.tla` | Local deliberate fault: each process reads its neighbor before publishing its own flag |
| `reference/Handshake.tla` | Boolean payload specialization of TwoPhase; removes proof/refinement text and adds concrete properties |
| `reference/HandshakeFault.tla` | Same specialization with the producer guard deliberately removed |

The extracts do not claim to check the upstream TLAPS/refinement proofs. Original raw sources are retained to make each adaptation inspectable.

## Bounds and expected results

| Case | Domain | Expected result |
| --- | --- | --- |
| `jugs-safety` | Jug capacities 5 and 3; starts empty; six reference actions | `TypeOK` holds |
| `jugs-reach` | Same model | `NotSolved` fails with a state containing four gallons in the large jug; this is a goal witness |
| `jugs-overflow` | Adds a six-gallon fill | `TypeOK` fails |
| `ring-2`, `ring-3`, `ring-5` | Exactly 2, 3, or 5 participants; binary flags; three phases per participant | `TypeOK`, `PCorrect`, and `Inv` hold |
| `ring-read-first` | 3 participants with reversed operation order | `PCorrect` fails |

All models start from explicitly initialized state. These baseline configurations have no fairness assumptions. The ring permits an unchanged terminal step once every process has finished. These runs check finite-model safety and a reachability witness; they do not prove eventual completion or arbitrary participant counts.

## Run the baselines

Use Python 3 and a local TLC jar. Choose a new output directory for each run:

```sh
python3 scripts/conformance/check_public_baselines.py \
  --jar /path/to/tla2tools.jar \
  --search dfid \
  --out artifacts/public-baselines-local
```

Run this command from the repository root. `--java` selects a Java executable if `java` is not on the intended runtime. `--search bfs` selects breadth-first search; it is the runner's default.

The runner checks pinned source/adaptation hashes and the pinned jar, isolates each TLC temporary directory, caps invocations at 60 seconds, records reference input hashes/commands, and saves logs plus `results.json`. A control only counts as expected when TLC's message and exit codes identify the intended invariant. Parse errors, timeouts, and unexpected failures are not accepted as successful controls.

See [BASELINE.md](BASELINE.md) for the observed run and its limits.

## Mapping model state to the references

| Talia state | Reference state |
| --- | --- |
| `big`, `small` | `big`, `small` |
| `published[id]` | `x[id] = 1`; false maps to 0 |
| `observed[id]` | `y[id] = 1`; false maps to 0 |
| `Publish`, `Observe`, `Done` | `"a"`, `"b"`, `"Done"` |

The jug model computes a transfer amount before updating both fields. The reference defines a destination amount and derives the source remainder. The complete reachable transition relations match for the fixed capacities, including the separately modeled faulty-pour case; see [Jugs results](JUGS-RESULTS.md).

The ring model retains three separate maps, with booleans and named phases replacing binary integers and phase strings. Complete graph comparisons apply this correspondence at 2, 3, and 5 workers; see [compiler results](COMPILER-RESULTS.md). These compare state values and outgoing transitions, not just invariant outcomes or state counts.
