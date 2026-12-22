---------------------------- MODULE FairStutter -----------------------------
(* A's first alternative keeps x, its second one changes x from 2 on. Next   *)
(* never takes A (its guard x > 5 is false). ENABLED <<A>>_x holds at x = 2, *)
(* and no step of the behavior is an A step that changes x: a stutter        *)
(* satisfies A but is not an <<A>>_x step. No behavior is fair: Live holds.  *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == (x' = x) \/ (x >= 2 /\ x' = x + 1)
Up == x < 2 /\ x' = x + 1
Next == Up \/ (x > 5 /\ A) \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Up) /\ WF_x(A)
Live == <>(x = 3)
=============================================================================
