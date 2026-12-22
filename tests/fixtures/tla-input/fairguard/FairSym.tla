----------------------------- MODULE FairSym --------------------------------
(* A moved fairness formula with SYMMETRY or VIEW in the cfg: refused.       *)
EXTENDS Naturals, TLC
CONSTANT S
VARIABLES x, who
Init == x = 0 /\ who \in S
A == x >= 2 /\ x' = x + 1 /\ who' = who
Up == x < 2 /\ x' = x + 1 /\ who' = who
Next == Up \/ (x < 2 /\ A) \/ UNCHANGED <<x, who>>
Spec == Init /\ [][Next]_<<x, who>> /\ WF_<<x, who>>(Up) /\ WF_x(A)
Sym == Permutations(S)
V == x
Live == <>(x = 3)
=============================================================================
