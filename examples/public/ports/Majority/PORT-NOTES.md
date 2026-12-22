# Majority port notes

- Sequences are Talia lists (zero-based). The port keeps the TLA+ one-based index `i` as is and reads `seq[i - 1]`, so states are identical.
- `TypeOK` conjuncts `seq \in Seq(Value)` (MajorityProof/Majority.tla lines 35-36) and `cand \in Value` hold by typing. `Seq <- BoundedSeq` in MCMajority.cfg becomes `list.bounded(value, bound)` in `init`. `cnt \in Nat` is written `cnt >= 0`.
- `WF_vars(Next)` of `Spec` (Majority.tla) becomes `fair advance`. The cfg checks no temporal property.
- `CHECK_DEADLOCK FALSE` becomes `allow Deadlock`.
