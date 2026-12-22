# Paxos-Consensus-Voting port notes

This is a port of `MCConsensus.cfg`, `MCPaxos.cfg` and `MCVoting.cfg` (scenarios `mc_consensus`,
`mc_paxos`, `mc_voting`). Nothing was model checked. `talia validate` and `talia fmt`
pass.

## One model, three systems

The three .cfg files check three unrelated specifications, and a project has one `init`
and one `step`. `model.tal` holds all three: `consensus_model` and `voting_model` are
instances of `consensus.tal` and `voting.tal`, and Paxos.tla is written out in `model.tal`.
The param `checked_model` selects which system the `step` moves. The other two stay at
their initial state, so each scenario has the state space of its own .cfg. Every
invariant is a property of the whole model, so it is also evaluated (and holds
trivially) in the scenarios of the other two systems.

## Refinement

`MCPaxos.cfg` has `PROPERTY VotingSpecBar` (`V!Spec`) and `MCVoting.cfg` has
`PROPERTY ConsensusSpecBar` (`C!Spec`). Both are mapped instances with `refines`:
`voting_bar` (Voting under `votes <- votes, maxBal <- maxBal` of Paxos.tla) in
`mc_paxos_spec`, and `consensus_bar` (Consensus under `chosen <- chosen` of Voting.tla)
in `mc_voting_spec`. `voting.tal` and `consensus.tal` have a `step` and an empty `spec`
for this. Their actions are unchanged.

The mappings write out `paxos_votes` and `voting_defs.chosen` instead of naming them, and their binders
(`acc`, `bal_n`, `val_c`, ...) differ from the binders of the abstract module.

A further difference:

- When `model.tal` calls `voting_defs` fns and Voting, which also uses `voting_defs`, is a
  mapped instance, `talia validate model.tal` run in this directory gives `unknown name
  shows_safe_at` (an absolute path validates).
  So `Inv3` and `Inv4` read `V!ShowsSafeAt` and `V!Inv` through the mapped instance:
  `voting_bar.shows_safe` (a derived set of `<<Q, b, v>>` triples in `voting.tal`) and
  `voting_bar.inv`.

## Other differences

- `Quorum` is the constant `quorums`, the majority quorums of `acceptors`
  (`{q in subsets(acceptors) | 2 * |q| > |acceptors|}`), not a scenario value. It
  equals MCQuorum in both models that have one (`{{a1}}` and `{{a1, a2}, {a1, a3}, {a2, a3}}`)
  and is empty for the MCConsensus scenario, which has no acceptors. A quorum written as a
  scenario literal is rejected by `symmetric` (`A1 is named here, and a permutation ... changes
  this expression`). `MCQuorum == {{a1, a2}, ...}` is a CONSTANT override, so no state is affected.
- `Ballot` (Nat in Voting.tla and Paxos.tla) is the param `ballots`, bound to
  `MCBallot` (`{0, 1}`) by the scenario. In MCConsensus.cfg it is `{}` and unused.
- `Value` in `MCConsensus.cfg` is `{"a", "b", "c"}`, a set of strings. They are the
  constructors `V1`, `V2`, `V3`, which only matters for printed traces.
- `None == CHOOSE v : v \notin Value` is `None` of `Option(Value)`. A message field
  `mval` is `Option(Value)` in `model.tal`. The generic form (`Option(a)` in a message
  type with a type parameter) panics the compiler at `src/check/monomorphize.rs:408`,
  so the shared types are plain enums in `types.tal`.
- `MCConsensus!ISpec` starts from every `chosen` allowed by `IInv`
  (`chosen \in SUBSET Value`, at most one element), not from `Init`. The module has the
  param `inductive_init` for this: true in the `mc_consensus` scenario, false otherwise.
- `MCPaxos.cfg` and `MCVoting.cfg` `SYMMETRY MCSymmetry` is `symmetric acceptors, values`.
  In the MCPaxos scenario both sets have one element, so it is the identity.
- `TypeOK` of Consensus also has `IsFiniteSet(chosen)`, which holds for every subset of a
  finite set and is not written.

## Not ported

None of the three .cfg files checks these: `Consensus.tla` `Success`, `LiveSpec` and the
theorems; the proofs and theorem statements of `Voting.tla`; `MCPaxos.tla` `MCLSpec`,
`MCLiveness`, `MCISpec`, `MCIProp` and `MCInv`-style definitions in `MCVoting.tla`
(`MCSpec`, `MCInv`, `MCSpecI`, `MCInit`) and `ASSUME QuorumNonEmpty!:`; `Paxos.tla`
`THEOREM Spec => V!Spec`, and `TLAPS` or `FiniteSetTheorems` imports.
