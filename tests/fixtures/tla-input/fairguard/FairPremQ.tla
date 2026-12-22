----------------------------- MODULE FairPremQ ------------------------------
(* A WF written in an instanced module inside the PROPERTY (a <- 0 TLC says  *)
(* violated, as propfair/QIn) and a moved WF_y(A) of the                    *)
(* spec, which no behavior satisfies: TLC holds.                             *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Tog == x' = 1 - x /\ y' = y
A == y >= 0 /\ y' = y + 1 /\ x' = x
Next == Tog \/ (y < 0 /\ A)
Abs == INSTANCE FairPremAbs WITH a <- 0
Spec == Init /\ [][Next]_<<x, y>> /\ WF_y(A)
PIn == Abs!AFair
=============================================================================
