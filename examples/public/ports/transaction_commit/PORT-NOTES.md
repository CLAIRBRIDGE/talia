# transaction_commit port notes

All five entry files check natively and every property holds.

Five entry files, one per .cfg: `model.tal` (2PCwithBTM), `apt_commit.tal`, `paxos_commit.tal`,
`t_commit.tal`, `two_phase.tal`. They are independent models (each has its own `init` and `step`),
so none loads another with `use`. `talia check` finishes for all five. The native state counts are 1,245 (`model.tal`), 34
(`apt_commit.tal`), 1,321,761 (`paxos_commit.tal`), 34 (`t_commit.tal`) and 288 (`two_phase.tal`).

## Deliberate differences

| What | Why | Upstream |
| --- | --- | --- |
| Status strings (`"working"`, `"prepared"`, ...) are enum constructors. `Prepared`/`Commit`/`Abort` messages are `PreparedMsg`, `CommitMsg`, `AbortMsg` | Constructor names are global, so the RM status and message constructors need distinct names | TCommit.tla 5-21; TwoPhase.tla 55-60 |
| TCTypeOK, TPTypeOK, PCTypeOK, TypeOK keep their set-membership conjuncts, although the enum typing already enforces most of them | Kept so the invariants are named as upstream | TCommit.tla 10-13 |
| `APTCommit` is a copy of `t_commit.tal` over `Set(String)` | APTCommit.tla only adds Apalache annotations and `RMVal == {"r1_OF_RM","r2_OF_RM","r3_OF_RM"}` for TCommit. A module instance cannot take a scenario-bound set | APTCommit.tla 8-17 |
| `pc` of 2PCwithBTM is one map over `Process` values (`RmProcess(rm)`, `Tm`, `Btm`), the TLA+ `ProcSet = RM \cup {0} \cup {10}` | The ids 0 and 10 become constructors | 2PCwithBTM.tla 62, 65-67 |
| 2PCwithBTM `when rm_state[rm] == Working \|\| rm_state[rm] == Prepared` replaces `rm_state[rm] in {Working, Prepared}` | `talia fmt --check` accepts the `in` form in a `when` with an `else`, and the check gives the same 1,245 states | 2PCwithBTM.tla 70 |
| `Maximum(S)` is `set.max(s union {-1})` | Same value for every S (the recursive definition returns -1 for the empty set and the largest element otherwise, and all elements here are >= -1) | PaxosCommit.tla 35-43 |
| `(CHOOSE m \in mset : m.bal = maxbal).val` is `pick` over the values of the phase 1b messages at `maxbal` | All phase 1b messages for one instance and ballot carry the same value: at most one phase 2a message exists per (ins, bal), because Phase2a is disabled once one is sent and RMPrepare and RMChooseToAbort are mutually exclusive | PaxosCommit.tla 173-174 |
| `Ballot`, `Majority` and the other CONSTANTS are scenario params. `Ballot \subseteq Nat` etc. are an `assume` | Scenario literals | PaxosCommit.tla 52-59 |
| `CHECK_DEADLOCK FALSE` in TCommit.cfg and APTCommit.cfg is `allow Deadlock` (`t_commit.tal:80`, `apt_commit.tal:78`) | Deadlock is allowed, as `CHECK_DEADLOCK FALSE` does in TLC | TCommit.cfg, APTCommit.cfg |
| Fairness (`WF_vars(RManager(self))`, `WF_vars(TManager)`, `WF_vars(BTManager)`) is stated as `fair` clauses | 2PCwithBTM.cfg has no PROPERTY, so nothing uses it | 2PCwithBTM.tla 156-158 |

## Not ported

- `Termination` (2PCwithBTM.tla 160) is not in the .cfg.
- `THEOREM TPSpec => TC!TCSpec` (TwoPhase.tla 173) and `THEOREM PCSpec => TC!TCSpec` (PaxosCommit.tla 280): no .cfg checks them, and a mapped refinement would add a check that the .cfg does not run.

## PaxosCommit: cfg, constants and message checks

The cfg selects only PCTypeOK and PCSpec. The original uses Integers and has
no CommunityModules override, constraint, VIEW or symmetry. Constants remain
two resource managers, three acceptors, pair majorities and ballots {0,1}.
Refinement THEOREMs are still not runtime checks. State and message enums give
a bijective encoding of the original records and strings.

Message membership now uses one pass with a constructor case, as the original
msgs in SUBSET Message does. The same ballot, instance, acceptor and value
checks remain. The old form scanned msgs once for each of four constructors.

PCTypeOK also checks each acceptor map domain against Acceptor, as the original
nested function-set membership does.
