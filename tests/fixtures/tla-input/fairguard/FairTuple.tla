----------------------------- MODULE FairTuple ------------------------------
(* WF_<<x, y>>(A) where A changes only y: ENABLED <<A>>_<<x, y>> holds       *)
(* everywhere, and Next never takes A, so no behavior is fair.               *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = FALSE
A == x' = x /\ y' = ~y
Up == x < 2 /\ x' = x + 1 /\ y' = y
Next == Up \/ (x > 5 /\ A) \/ UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Up) /\ WF_<<x, y>>(A)
Live == <>(y = TRUE)
=============================================================================
