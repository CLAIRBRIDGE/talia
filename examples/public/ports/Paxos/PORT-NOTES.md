# Paxos port notes

This port targets the unsymmetrized model `b1` (the comparison model of the last section): acceptors
`{a1, a2, a3}`, values `{v1, v2}`, the three two-acceptor majority quorums,
and ballots `0..1`.

## Check result

| Check | Result |
| --- | --- |
| TLA+ `b1` baseline | All checks passed; 3,921 distinct states, 23,563 generated states, depth 17. Recorded from an earlier TLC run of the upstream model; not rerun. |
| Talia TLC jobs | `talia check --engine parity`: "3,921 states, 13,362 transitions (tlc and native agree)"; every job below holds. |
| Talia native structural check | Holds; 3,921 distinct states and 13,362 unique source/destination transitions. |
| Talia native `inv` | Holds over all 3,921 states. |
| Talia native `agreement` | Holds over all 3,921 states. |
| Talia native `value_can_be_chosen` | Witness found in six transitions. |

The native distinct-state count matches the TLC baseline exactly. The port uses
a one-to-one representation of all four message record variants and preserves
the original `Init` and `Next` relation, including the stuttering send of an
already-present phase-1a message. No state-count adjustment was needed.

The native transition total is not comparable to TLC's generated-state total.
The native explorer counts each `(source state, destination state)` edge once,
so duplicate action labels and duplicate successors count as one edge. TLC's generated
count includes each successor that TLC generates. The text report of `talia check` has no depth line.
`--engine-log FILE` writes one `level` event for each search level: 17 events for this model (levels 0 to 16), the same depth as the TLC baseline (17).

The native command exits 0:

```text
talia check examples/public/ports/Paxos/model.tal --engine native
```

All five jobs match their expectations (the types and ranges check, `voting_bar`, `inv`, `agreement` and
`value_can_be_chosen`), and the search explores 3,921 states and 13,362 transitions.

## Translation notes

| TLA+ text or construct | Talia port | Severity | Smallest useful language change |
| --- | --- | --- | --- |
| `CONSTANT Value, Acceptor, Quorum`; cfg substitutions for the b1 model | Closed `Acceptor` and `Value` types plus `acceptors`, `values`, `ballots`, and `quorums` constants | Fine for this fixed model, but awkward for reusable configurations | - |
| `Ballot == Nat`, overridden by `0..MaxBallot` in Paxos and Voting | `ballots = {0, 1}` | Fine for finite model checking, but a blocker for the unbounded specification | - |
| `ASSUME QuorumAssumption == ...` | `assume quorum_assumption { ... }` with `subseteq` and `intersect` | Fine | None. |
| `NQuorum == {{a1,a2}, {a1,a3}, {a2,a3}}` and the more general idea of deriving quorums from `SUBSET Acceptor` | The three b1 quorums are a nested set literal | Fine for b1, but awkward for a generic majority model | The existing `.subsets` plus a set-filter literal can express the generic form. |
| `None == CHOOSE v : v \notin Value` | Added `NoValue` to the `Value` enum but excluded it from the `values` constant | Awkward | - |
| `Ballot \cup {-1}` and `Value \cup {None}` | Ballot-bearing fields and state use `-1..1` or `0..1`. `NoValue` remains an explicit `Value` constructor | Fine for the bounded b1 model. An ordered optional ballot would model the sentinel more directly | - |
| Heterogeneous record union `Message == [type:{"1a"}, ...] \cup ...` | One `Message` type with `Prepare`, `Promise`, `Accept`, and `Accepted` constructors | Fine. Message types fit this directly | None. |
| Field access after a test such as `m.type = "1b"` followed by `m.acc`, `m.bal`, and `m.mbal` | Constructor patterns bind fields directly in actions and quantifiers. The common `ballot` field is read as `message.ballot` | Fine | None. |
| `msgs \subseteq Message` plus record-set field domains | `messages: Set(Message)` plus ranged constructor fields makes generated `TaliaTypeOK` recursively check every ballot inside the message set | Fine for ballot bounds. Enum fields remain statically typed as `Value`/`Acceptor` | None for this bounded model. |
| `Send(m) == msgs' = msgs \cup {m}` | Primed write with the new operator syntax: `messages' = messages union {m}` | Fine | None. |
| `[maxBal EXCEPT ![a] = b]` and simultaneous updates | `max_ballot'[acceptor] = ballot` inside one `next` block | Fine | None. |
| `\E m \in msgs` with primed writes inside the existential | Pattern choices such as `choose Accept(ballot, value) in messages` inside `phase2b` | Fine | None. |
| `LET Q1b == {m \in msgs : ...}` and `Q1bv == {m \in Q1b : ...}` | Nested `any`/`all` expressions destructure only `Promise` messages, without tag-test helper functions | Fine, though the argmax remains verbose | A local derived set could make the expression shorter, but no syntax change is required. |
| Argmax over possibly empty `Q1bv`: `Q1bv = {} \/ \E m \in Q1bv : \A mm \in Q1bv : m.mbal >= mm.mbal` | Preserved the empty/nonempty split and expressed the maximum with nested `any`/`all` in `quorum_allows` | Awkward but fully expressible | - |
| `votes == [a \in Acceptor \|-> {<<m.bal,m.val>> : ...}]` | Kept votes derived rather than stored and exposed `voted_for(a,b,v)` as a predicate over `Accepted` messages | Awkward | - |
| `V == INSTANCE Voting` and `V!Spec` (the PROPERTY of MCPaxosTiny.cfg) | `voting.tal` (Voting.tla of PaxosHowToWinATuringAward) with `inst voting_bar = voting(...) maps { votes = ..., max_bal = max_ballot }` and `refines voting_bar` in `spec main` | Fine | None. |
| `C == INSTANCE Consensus` and `V!C!Spec` | Not ported, because MCPaxosTiny.cfg does not check it | Not checked by the compared cfg | None for this model. |
| `V!ShowsSafeAt`, `V!Inv` | Inlined `shows_safe_at`, `votes_safe`, and `one_value_per_ballot` | Awkward: Talia can express it, but the text is verbose | - |
| `Inv!1` through `Inv!4` positional conjunct references | Generated `TaliaTypeOK` handles type/range safety. The port keeps named `inv` and `agreement` properties | Fine. The positional names are only a convenience of the wrapper | No change needed, because named invariant clauses are clearer. |
| `Inv` of PaxosHowToWinATuringAward/Paxos.tla (the compared model) | `inv` has every conjunct of it: `maxBal[a] >= maxVBal[a]`, the `2b` clause, and the `TypeOK` facts that the types do not carry (the value of a `2a` or `2b` message is in `values`, not `NoValue`); it also keeps `votes_safe` and `one_value_per_ballot` | Fine | None. |
| `Agreement == \A x,y \in V!chosen : x = y` and Consensus's `Cardinality(chosen) <= 1` | Pairwise quantification over the two choosable values using the derived `chosen` predicate | Fine, though more verbose because `chosen` is not a materialized set | - |
| `SYMMETRY Permutations(Acceptor) \cup Permutations(Value)` | No `symmetric` clause. The comparison is intentionally against unsymmetrized b1 | Not used: the 443-state symmetric TLC check is not compared | - |
| TLA+ `THEOREM` declarations and TLAPS proof steps | Omitted. The finite model checks the authored properties | Blocker for proof portability, but outside the requested finite check | - |
| Consensus liveness `<>(chosen # {})` under weak fairness | The requested progress check is `reach value_can_be_chosen`, which shows possibility, not inevitability | Fine for the requested reach property, but not equivalent to liveness | No change is needed for the port request. A faithful liveness port would use a temporal property plus the required fairness clauses. |

## Line counts

Measured with `wc -l`:

| File | Lines |
| --- | ---: |
| Upstream `Paxos.tla` | 217 |
| Talia `model.tal` | 281 |

The Talia file is 64 lines longer (about 1.3x). Most of the extra lines are inlined
predicates that replace module/refinement reuse. Pattern binders
removed the exhaustive message-tag helper layer.

## Upstream comparison model

The port follows `specifications/Paxos/Paxos.tla`, but that folder ships only a 1-acceptor config. The live comparison (`scripts/conformance/validate_ports.py`) therefore runs the upstream `specifications/PaxosHowToWinATuringAward/MCPaxos.tla` with `MCPaxosTiny.cfg`. It is the same algorithm with the same constants as b1 (3 acceptors, 2 values, majority quorums, ballots 0..1) and the same 3,921 distinct states. Its `Inv` is stronger.
