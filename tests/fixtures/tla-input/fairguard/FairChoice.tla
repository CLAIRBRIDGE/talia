----------------------------- MODULE FairChoice -----------------------------
(* A chooses c' in {c, ~c}: ENABLED <<A>>_c holds by the choice ~c. Next     *)
(* never takes A (its guard n > 5 is false), so no behavior is fair.         *)
EXTENDS Naturals
VARIABLES c, n
Init == c = FALSE /\ n = 0
A == c' \in {c, ~c} /\ n' = n
Up == n < 2 /\ n' = n + 1 /\ c' = c
Next == Up \/ (n > 5 /\ A) \/ UNCHANGED <<c, n>>
Spec == Init /\ [][Next]_<<c, n>> /\ WF_<<c, n>>(Up) /\ WF_c(A)
Live == <>(c = TRUE)
=============================================================================
