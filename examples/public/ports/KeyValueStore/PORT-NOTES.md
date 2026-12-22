# KeyValueStore port notes

The port covers everything in the checked models. The sections below give the deliberate differences.

## Two entry files

Talia allows one `init` and one `step` per loaded model, so the two model-bearing
modules are separate entries: `model.tal` (MCKVS.tla over KeyValueStore.tla; three
scenarios) and `mckvsnap.tal` (MCKVsnap.tla over KVsnap.tla and ClientCentric.tla;
scenario `snap`, loading `client_centric.tal`). Validate each separately.

## Names

- `Update` (`Update(t, k, v)`) is `update_val` in
  model.tal, and the KVsnap `UPDATE` label action is `update_snapshot`,
  because `update` is a Talia keyword.
- `state` is a keyword, so ClientCentric's `state` parameters are `db_state`.
- A scenario and a spec cannot share a name, so the scenario `safety_small` and the
  spec `safety_plain` (MCKVSSafetySmall.cfg has no SYMMETRY) have different names. The
  SYMMETRY models (Large, Medium) run under spec `safety_symmetric`.
- `NoVal == CHOOSE v : v \notin Val` and the cfg's `NoVal = NoVal` become the enum
  constructor `NoVal` of `Value` (model.tal) / `Id` (mckvsnap.tal). The enum
  also lists constructors outside the scenario's `val`, `key` and `tx_id`
  sets (`type_invariant` checks against the parameter sets, not the enum).

## KVsnap.tla (PlusCal)

The port follows the translated TLA+. `pc` is a `Label` enum. `Spec`'s
`WF_vars(t(self))` is `fair t` (each instance), `Terminating` is the stuttering
action `terminating` (so deadlock is not reachable, as in TLC), and `Termination`
is `temporal termination`.

- `SetToSeq(S) == CHOOSE f \in [1..Cardinality(S) -> S] : IsInjective(f)` is a
  list in key order: `[r(k, ...) for k in set.to_list(read_keys[self])]`. Each key
  occurs once, and `Key` holds no symmetric value, so a permutation of `tx_id` keeps
  this order. A sort of the operations would read the order of `Id` values, and the
  compiler rejects that under `symmetric tx_id`. TLC's CHOOSE picks some other
  injective ordering. The order of operations inside one transaction's log is observable
  only through `earlierInTransaction`, which compares a write with a later read.
  All writes follow all reads, so the checked property does not depend on the
  order. The state space differs only in the order of equal-content log lists
  (`ops` states with permuted read or write runs). For this reason the distinct-state
  count can differ from TLC.
- `ClientCentric.tla` is ported only as far as `SnapshotIsolation` reaches
  (`Serializability`, `StrictSerializability`, `ReadCommitted`, `ReadUncommitted`,
  `TypeOK` of that module are not used by MCKVsnap.cfg, where `Serialization` is
  commented out and `BaitInv` is not listed). `INSTANCE ... WITH Keys <- Key,
  Values <- TxId \union {NoVal}` is a concrete module over `Key` and `Id`;
  operations use `OpKind` (`ReadOp`, `WriteOp`) for the "read"/"write" strings.
- `Util.INTERSECTION(setOfSets)` (a `ReduceSet` of `\intersect` over the sets with
  `UNION setOfSets` as base) is written as membership in every member set in
  `complete`. The set of sets always contains `readStatesForEmptyTransaction`,
  so the two agree. `satisfyIsolationLevel(..., CT_SI)` is inlined in
  `satisfies_snapshot_isolation` (no operator-parameter), and `ReduceSeq`
  (`FoldFunction` over a sequence) is `functions.fold_list`, a left fold in
  index order. `Util.Index` is `list.index_of`, and indices are zero-based.
- BaitInv, `TLCGet("level")`, and the commented-out `Serialization` are not
  ported (not part of the checked model; BaitInv is not in the cfg).
- Types `Key`, `Id` and `OpKind` are in `client_centric.tal`, and `mckvsnap.tal` reads
  them through `use client_centric *`. A loaded file does not see the names of the
  entry file, so the types cannot be in `mckvsnap.tal`.

## Shapes that the port avoids (no change of meaning)

`Key`, `Id` and `OpKind` are in `client_centric.tal`, beside the functions that use them. A `pub fn` of a file
loaded with `use` can use `Map(Key, Int)` in its signature (`talia check`: the invariant holds). A parameterized
type with a field of another type, `type R(v) { R(op: Op, value: v) }`, checks in one file, and in a file loaded
with `use` it gives `lib2.tal:3:19: unknown type variable Op; add it to the parameters: type R(v, Op)`.
The port does not use that form. Generic
(`k`, `v`) versions of the ClientCentric helpers also failed (a named
generic function passed to `fold_list`: "unknown name", and a panic in
`src/check/monomorphize.rs:408:44`), so the module is concrete over `Key` and `Id`.
