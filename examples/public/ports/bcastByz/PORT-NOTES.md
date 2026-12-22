# bcastByz port notes

- `Init` and `InitNoBcast` differ only in the initial `pc`. Talia allows one `init`, so the Bool
  param `no_bcast` selects `InitNoBcast` (`bcast_byz_no_bcast`). `bcast_byz` uses `Init`.
- `Spec` (with `WF_vars(\E self \in Corr: ReceiveFromCorrectSender(self) /\ ...)`, lines 169-174)
  is `spec main` with `fair correct_progress`. `SpecNoBcast` (line 180) is `spec spec_no_bcast`, with no fairness.
  Next's `ReceiveFromAnySender` branch and the self-loop are the `step` choices.
- Each spec has a `check` list with the properties of its cfg: `spec main` does not check `unforg`
  (it does not hold there), and `spec_no_bcast` does not check `unforg_ltl`.
- Messages `<<p, "ECHO">>` are tuples `(Int, String)`. `pc` values `"V0"` etc. are an enum `Location`.
- `FCConstraints` conjuncts `IsFiniteSet(Corr)`, `IsFiniteSet(Faulty)`, `IsFiniteSet(ByzMsgs)`
  (upstream lines 245-249, 252-253) are omitted. Every Talia set is finite, so they are vacuous.
- `Corr` and `pc`: `Corr \in SUBSET Proc` with `Cardinality(Corr) = N - F` is a `choose`
  over the filtered subsets. `pc \in [Proc -> {V0,V1}]` is a `choose` over the subset of V1 processes.
