# FiniteMonotonic port notes

Native checks (`talia check`): `mc_crdt.tal` finishes with 25,000 states and `mc_replicated_log.tal` with 1,363
states, and all their properties hold. `mc_distributed_replicated_log.tal` finishes with 37 states on native, TLC and parity, with the same verdicts. Its results are
conditional on an unverified view (`drop_common_prefix`), so `talia check` exits 1 without `--unverified-view`. `in_sync` has a
Counterexample, as the spec expects. Without the view the space is infinite, and neither engine ends.

The port has five models, with one entry file each. They cannot share one entry because a Talia
model has one `init` and one `step`, and the upstream models differ in state and
in `Next`.

| Entry file | Upstream config | Scenario |
| --- | --- | --- |
| `model.tal` (with `crdt.tal`) | `APCRDT.cfg` | `ap_crdt` |
| `ap_replicated_log.tal` (with `replicated_log.tal`) | `APReplicatedLog.cfg` | `ap_replicated_log` |
| `mc_crdt.tal` (with `crdt.tal`) | `MCCRDT.cfg` | `mc_crdt` |
| `mc_replicated_log.tal` (with `replicated_log.tal`) | `MCReplicatedLog.cfg` | `mc_replicated_log` |
| `mc_distributed_replicated_log.tal` | `MCDistributedReplicatedLog.cfg` | `mc_distributed_replicated_log` |

`crdt.tal` and `replicated_log.tal` are not entry files, because they have no `step`.
Each property is in the entry whose cfg checks it, because a Talia spec checks every
property in the loaded files. `APReplicatedLog.cfg` checks only `Safety`, and `APCRDT.cfg` has no
liveness property. Node and Transaction model values are enum constructors.
`DistributedReplicatedLog.tla` is merged into `mc_distributed_replicated_log.tal`.
`APDistributedReplicatedLog.tla` has no cfg and is not ported. `CRDT_proof.tla`
is a proof module.

## Not covered

| What | Upstream lines | Why |
| --- | --- | --- |
| `Monotonicity == [][Monotonic]_counter` | `CRDT.tla` 17 | No config checks it. MCCRDT.cfg comments it out, and reduction violates it. The port omits it, so that the checker checks no property that a config did not request. |
| `ASSUME TLCGet("-Dtlc2.tool.impl.Tool.cdot") = "true"` | `MCCRDT.tla` 9, `MCReplicatedLog.tla` 9 | This is a tooling flag, and the port drops it. `\cdot` itself is ported (see below). |
| Unused `THEOREM`s, `InsufficientlyFairSpec*`, `EffectivelyFalseSpec*`, `ExecFairSpec` | `ReplicatedLog.tla` | No config selects them (`MCReplicatedLog.cfg` comments them out). |

## Translation choices

- `A \cdot Reduction` is one Talia action. The intermediate counters/log are `let` values, and the action applies `Reduction` to them. It is a single step, like TLC's composition.
- `VIEW DropCommonPrefix` is `view drop_common_prefix`, and `AllExtending` is the temporal property `all_extending`, a step formula in `always { eventually { ... } }`.
- The second conjunct of `Fairness` (`CRDT.tla` 55: `<>[][\E n, o \in Node : Gossip(n, o)]_vars`) and of `WriteFairSpec` (`ReplicatedLog.tla` 64: `\A n, tx : <>[][WriteTx(n, tx)]_vars`) are assumptions on steps, and Talia fairness is only about actions. Each becomes the hypothesis of the checked property: `fair_convergence` is `eventually { always { ... } } => convergence`, which is `FairSpec => Convergence` (and `WriteFairSpec => Convergence`) with the first conjunct as `fair gossip` (`fair write_tx`).
- `ReductionNext` has plain and composed variants with the same result when `m = 0`. The port keeps both, as upstream does. Fairness is `fair gossip` and `fair write_tx`.
- `MCCRDT` and `MCReplicatedLog` redefine `increment`/`gossip` and `write_tx`/`execute_tx` for `ReductionNext`. `Constraint` is `derived constraint_ok`, and each spec names it with `constraint`. As in TLC, the checker checks a state that fails the constraint but does not expand it.
- `APCRDT` and `APReplicatedLog` have unbounded state (`Nat` counters, `Seq`). They are for the symbolic engines.
- The `ap_*` scenarios use enum constructors for `"n1_OF_NODE"` etc.

## `Map(k, Map(k2, v))` in a used file

`talia validate` accepts an imported file that has a `fn` indexing a parameter of type `Map(k, Map(k2, v))`, even if nothing uses the function. These two files validate ("Validated 6 declarations and 1 checking jobs"):

`crdt.tal` (`use`d file):

```talia
type Node {
  N1
  N2
}

fn g(c: Map(Node, Map(Node, Int)), n: Node) -> Int { c[n][n] }
```

Entry file:

```talia
use crdt *

state x: Int

init { x = 0 }

step { next {} }
```

`crdt.tal` keeps only helpers over one row, `Map(Node, Int)`, and the whole-matrix steps are written inline in the actions.

## The composed actions

The composed CRDT and replicated-log actions combine each scalar update
with reduction. They do not build an intermediate whole counter map. Plain
and composed alternatives remain, including the m=0 overlap, as upstream.
The replicated-log action still appends and slices the log as upstream does.

The fairness form is unchanged. Talia's `eventually { always { action } }`
already emits `<>[][Action]_vars`, including stuttering. The port puts this
conjunct in the property hypothesis and keeps WF as `fair gossip` / `fair
write_tx`. This checks the original implication. Talia's extra dependency
checks remain enabled. The original cfg has no equivalent diagnostic pass.

`talia check --engine parity` gives 25,000 CRDT states and 1,363 replicated-log states, and TLC and native agree on both counts. The check of the original upstream models with TLC was not rerun.

## The selected cfgs and the emitter

The selected cfgs still request TypeOK, Safety and Convergence with their
original state constraints. Plain and composed actions stay. The temporal
hypothesis still states the extra eventual-stuttering assumption from Spec.
FiniteSetsExt is on both TLC classpaths. Its Java override class was inspected
and has no Min method. Min is a TLA+ choice and comparison on both sides.

The emitter proves whether a fair action is an unconditional alternative
of Next, with matching quantified domains. When it proves this, it emits WF(Action)
instead of WF(Action /\ Next). Guards, assertions, unknown domains and unused
existential choices keep the conjunction. This removes repeated full Next
work from the TLC fairness check and preserves the relation.

Plain increment/gossip and write/execute actions update the outer key
directly, without first creating a replacement outer map. Increment retains
an inner row update, because direct two-key writes hit a compiler name-resolution
blocker. Composed variants still reduce all counters as the original does.


The port does not choose an unused second node around increment and
increment-with-reduction. Each n itself witnesses that choice, so the Next
relation is unchanged, including the empty-node case. All four named actions,
the m=0 overlap and gossip fairness remain.
