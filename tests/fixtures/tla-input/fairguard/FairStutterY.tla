---------------------------- MODULE FairStutterY ----------------------------
(* As FairStutter, with WF_x(A) where A's first alternative keeps x and      *)
(* toggles y. B makes such steps, so they satisfy A, but none is an <<A>>_x  *)
(* step: the cycle on y at x = 2 is not fair to A, and Live holds. (Native   *)
(* has no edge for a step that changes no variable, so FairStutter alone     *)
(* does not tell a T without the test x' != x from the right T.)             *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == (x' = x /\ y' = 1 - y) \/ (x >= 2 /\ x' = x + 1 /\ y' = y)
Up == x < 2 /\ x' = x + 1 /\ y' = y
B == x = 2 /\ x' = x /\ y' = 1 - y
Next == Up \/ B \/ (x > 5 /\ A) \/ UNCHANGED <<x, y>>
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Up) /\ WF_x(A)
Live == <>(x = 3)
=============================================================================
