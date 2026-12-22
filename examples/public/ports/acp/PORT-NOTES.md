# acp port notes

The port has each check that a cfg selects.

## Entries

`model.tal` selects only `acp_sb_tlc`. `nb.tal` retains the Nb, NbWrong and
ApacpSb variants and scenarios. `port.json` routes each cfg to its entry.

## Separate SB entry

`model.tal` selects ACP_SB_TLC.cfg only. Its participant record has the five
fields of ACP_SB.tla. The record has no NB-only `forward` map. `model.tal` declares no
`invariant` and no `temporal` property, as the cfg selects none. Coordinator steps are outside the participant
choice, as in `progN`, so they are not repeated for each participant. Its Spec retains the original weak
fairness. No temporal job needs a fairness dependency check.
`nb.tal` keeps the NB and AP entries, and `port.json` selects the entry.

## Properties are guarded by variant

NB/AP properties are shared by the scenarios in `nb.tal`, but each .cfg lists only some of them
(ACP_NB_TLC.cfg: AC1 AC2 AC3_1 AC4_alt AC3_2 AC5; ACP_NB_WRONG_TLC.cfg: AC1;
ACP_SB_TLC.cfg: none, every PROPERTIES line is commented out; APACP_SB.cfg: INVARIANT
TypeInv). Each property starts with `variant == ...` so it is checked in full in the
scenarios that list it and holds vacuously in the others. `ac1` is checked in Nb
(`Holds`) and NbWrong (`Counterexample`, spec `acp_nb_wrong_spec`).

## Equivalent rewrites

- `[]` state properties AC1, AC2, AC3_1 are `invariant`. `AC4_alt == [][...]_<<participant>>`
  is the step invariant `ac4_alt` (ACP_NB_TLC.tla lines 11-14). `<>` properties AC3_2 and
  AC5 are `temporal ... eventually`.
- `participants -> record` initial choice (`participant \in [participants -> [vote : {yes, no}, ...]]`)
  is a choice of the set of yes-voters among `set.subsets(participants)`, one initial state
  per vote function.
- Fairness `\A i : WF(\E j : parProgNB(i, j))` is `fair par_prog_nb`, where the action has
  parameter `i` and the `j` quantifier inside. `fair` on a parameterized action applies to each
  instance. `WF(parProg(i))` is `fair par_prog`. `WF(coordProgB)` is `fair coord_prog_b`.
  Death actions are outside fairness as upstream. See ACP_SB.tla lines 247-250 and ACP_NB.tla
  lines 127-128.
- ACP_NB_WRONG_TLC.tla `abortOnTimeout(i)` is textually identical to ACP_NB.tla's and is
  the shared action `abort_on_timeout`.
- Tag constants (`yes`, `no`, `commit`, ...) are enum constructors. The APACP_SB.cfg strings
  and `participantsVal` strings are the same free values. `Waiting`/`Notsent` are in the
  shared enums `Vote`/`Decision`. The init keeps the type constraints (`vote in {yes, no}` and so on),
  and `type_inv` checks them.
- `CHECK_DEADLOCK FALSE` in every .cfg is `allow Deadlock`.

## Not ported

- `Perms == Permutations(participants)` in ACP_NB_TLC.tla / ACP_SB_TLC.tla: every
  `SYMMETRY Perms` line in the .cfg files is commented out, so the port has no `symmetric` clause.
- Properties used only on commented-out .cfg lines (AC4, FaultyStable, VoteStable,
  StrongerAC2, StrongerAC3_1, NoRecovery, DecisionReachedNoFault, AbortImpliesNoVote,
  AllCommit, AllAbort, AllCommitYesVotes, TypeInvNB) and `ACP_NB_WRONG_TLC.cfg`'s
  undeclared `timeout` constant.

## Native check of `model.tal`

`talia check model.tal` finishes with 54,944 states and 201,630 transitions. The only job is
`types and ranges`, the check that each state value is inside its declared type and range,
and it holds. The run prints no warning and no dependency note.
