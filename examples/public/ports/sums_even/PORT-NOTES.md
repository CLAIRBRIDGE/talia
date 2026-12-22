# sums_even port notes

- sums_even.tla has no variables, Init or Next. TLC only checks `ASSUME T1` in MC_sums_even.tla (distinct states: 0). Talia requires `state`, `init` and `step`, so `model.tal` declares `state placeholder: Bool` with `init { placeholder = True }` and `step { next {} }`. The model therefore has one state instead of zero. The placeholder state does not change the `assume` declarations.
- `Nat <- NatOverride` (MC_sums_even.cfg line 3), `NatOverride == 0 .. MaxNat` (MC_sums_even.tla line 4): `nat_override` is `0..max_nat`, and `t1` quantifies over it. `MaxNat = 1000000` (cfg line 2) is the `max_nat` binding of scenario `mc_sums_even`.
- `THEOREM T1 == \A x \in Nat: Even(x+x)` (sums_even.tla) is written as `assume t1`, matching `ASSUME T1`. The TLAPS proofs (the first THEOREM and the step-wise proof of T1) are skipped. `Odd` is ported but only used by the skipped proof.
- The spec has no `expect` clauses, because upstream has no invariants or properties.
