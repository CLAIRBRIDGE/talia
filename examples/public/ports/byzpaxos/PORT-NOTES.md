# byzpaxos port notes

This port has the four models of `specifications/byzpaxos`: `BPConProof.cfg`, `Consensus.cfg`,
`PConProof.cfg` and `VoteProof.cfg` (scenarios `bp_con_proof_cfg`, `consensus_cfg`,
`p_con_proof_cfg`, `vote_proof_cfg`). No model was checked. `talia validate model.tal`
and `talia fmt --check` pass. Proof-only content of the four modules (THEOREM, LEMMA, the
proofs, `LiveSpec` and `LiveAssumption` of VoteProof, the `CSpec`/`CLiveness` text after the
`====` line of PConProof) is not ported because no .cfg uses it.

## One model, four systems

The four .cfg files check four different specifications, and a project has one `init` and
one `step`. `model.tal` instantiates the four modules (`consensus.tal`, `vote_proof.tal`,
`p_con_proof.tal`, `bp_con_proof.tal`) and the param `checked_model` selects which one the
`step` moves. The other three stay at their initial state, so each scenario has the state
space of its own .cfg. Every property is checked in every job, so each invariant is also
evaluated (and holds trivially) in the scenarios of the other systems. `success` is
`eventually { checked_model != Consensus || consensus_model.chosen != {} }` for the same
reason. The constants of the systems that are not checked take the BPConProof.cfg values
in every scenario so that their `assume` clauses hold.

## Constants

| TLA+ / .cfg | Talia |
| --- | --- |
| `Value`, `Acceptor`, `FakeAcceptor` model values | enums `Value` (V1, V2, V3) and `Acceptor` (A1, A2, A3, Fa1) in `types.tal`; params `values`, `acceptors`, `fake_acceptors` |
| `Quorum`, `ByzQuorum`, `WeakQuorum` | params `quorums`, `byz_quorums`, `weak_quorums` |
| `Ballot == Nat`, overridden by `Ballot = {0, 1, 2}` | param `ballots`. Ballot-valued state and message fields are `Int`, and TypeOK checks the range |
| `None == CHOOSE v : v \notin Value`, cfg `None = None` | `None` of `Option(Value)` |
| `Consensus.cfg` `Value = {v1, v2, v3}` | scenario `consensus_cfg`; the other three use `{V1, V2}` |

`BallotAssump` (`(Ballot \cup {-1}) \cap Acceptor = {}`) is not an `assume`. Ballots are
integers and acceptors are constructors, so it holds by construction. `bmsgsFinite`
(`IsFiniteSet`) is `True`, because every set of the model is finite. `Inv` of BPConProof is one
derived value, the conjunction of its ten conjuncts, checked as the invariant
`bp_con_proof_inv`.

## Refinement

`VoteProof.cfg` has `PROPERTIES Refines` (`Refines == C!Spec`, `C == INSTANCE Consensus`).
`Refines` is the mapped instance `consensus_bar` with `refines consensus_bar` in `vote_proof_spec`.
`consensus.tal` has a `step` and an empty `spec` for it. The mapping writes out
`vote_defs.chosen` on `vote_proof_model.votes`. Its binders differ from the binders of the abstract module.

## Differences in the form of functions (meaning unchanged)

- In the modules used with `inst`, no function takes an `Acceptor`, `Value` or message-typed parameter or
  returns a message-typed set, and no function matches a constructor pattern on a parameter of a message type
  declared in another file. So:
  - `ShowsSafeAt` (PConProof.tla lines 325 to 332) is written out inside
    `phase1c`, its only use in a checked formula;
  - `sentMsgs(t, b)` is written as a pattern over `msgs` / `bmsgs` at each use (PConProof.tla
    `Phase1b`, `Phase2a`, `Phase2b`; BPConProof.tla `Phase1b`, `Phase2av`, `Phase2b`,
    `LearnsSent`);
  - `KnowsSafeAt(ac, b, v)` (BPConProof.tla lines 434 to 449) is the derived set
    `knows_safe_at` of the triples `(ac, b, v)` of `Acceptor x Ballot x Value` for which it
    holds, and its uses are membership tests. It differs from the operator only for
    arguments outside `Acceptor`, `Ballot` and `Value`, which no reachable state supplies
    (TypeOK checks the message fields);
  - the message types `Message` (PConProof) and `BMessage` (BPConProof) are declared in their
    own module files, not in `types.tal`.
- Operators over the state of VoteProof (`VotedFor`, `DidNotVoteIn`, `SafeAt`, `chosen`,
  `VInv1` to `VInv4`) are pure functions of `votes` and `max_bal` in `vote_defs.tal`, so
  `vote_proof.tal` and `p_con_proof.tal` (`V == INSTANCE VoteProof` with `votes` and `maxBal`
  substituted) share them.
- `SafeAt`, the recursive function `SA[bb \in Ballot]` of VoteProof.tla lines 212 to 225, is the
  recursive `fn safe_at ... decreases b`. The implication `(c # -1) => SA[c] /\ ...` is
  `c == -1 || (...)`, so the recursive call is never made for `c = -1`.
- `1bInv2` and `2avInv1` compare `m1 = m2` field by field after the equal `acc` and `bal` fields,
  since a pattern binds fields and not the whole message. `knowsSent[a] \subseteq 1bMessage` is
  `knows_sent[a] == {valid 1b messages of knows_sent[a]}`, and
  `knowsSent[a] \subseteq msgsOfType("1b")` is a subset test against the 1b messages of `bmsgs`.
- `Phase2av` binds `m` from the 1c messages of `bmsgs` with ballot `b` and then requires
  `KnowsSafeAt`, which is the same choice as `\E m \in {ms \in sentMsgs("1c", b) : KnowsSafeAt(...)}`.
- The refinement mapping `msgs` of BPConProof.tla (`1bRestrict`, `1bmsgs`, `1cmsgs`, `2amsgs`)
  is built in full with the message type `PMessage`, because `1bInv1`, `2avInv3` and `accInv` test
  membership in `msgs`. `P == INSTANCE PConProof WITH maxBal <- PmaxBal`, `PmaxBal`,
  `MaxBallot`, `AbstractSpec` and the theorems are not ported, because `BPConProof.cfg` checks only
  `INVARIANT Inv`.

## Deadlock

`Consensus.cfg` and `VoteProof.cfg` have `CHECK_DEADLOCK FALSE`, so those specs `allow Deadlock`.
`PConProof.cfg` and `BPConProof.cfg` check deadlock. Both next-state relations are always
enabled (a leader may re-send a message that is already in the set, a stuttering step).

## Size

`BPConProof.cfg` is the manifest's `unknown` model. The fake acceptor may send any of
the 2,316 messages of `FakingAcceptor`, and each of its 1b messages carries any of the 64 subsets
of `m2av`, so the state space is far larger than the other three. The other three scenarios finish with 4 (`consensus_cfg`), 6,962 (`vote_proof_cfg`) and 1,009,133 (`p_con_proof_cfg`) states. `talia check model.tal --scenario bp_con_proof_cfg --max-millis 12000` stops this scenario by the time limit; it gives no full count. `faking_acceptor`
builds that set with `set.subsets` in every state.
