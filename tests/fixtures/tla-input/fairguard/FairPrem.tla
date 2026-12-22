----------------------------- MODULE FairPrem -------------------------------
(* WF_x(A) where Next calls A only behind x < 2, which A's own test x >= 2   *)
(* contradicts: no fair behavior exists. The import checks the fairness as a *)
(* premise of the parts of a PROPERTY that TLC checks under fairness, and    *)
(* never of an initial predicate, []P or [][A]_v.                            *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x >= 2 /\ x' = x + 1 /\ y' = y
Up == x < 2 /\ x' = x + 1 /\ y' = y
Next == Up \/ (x < 2 /\ A) \/ UNCHANGED <<x, y>>
SpecUp == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Up) /\ WF_x(A)
SpecSF == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Up) /\ SF_x(A)
InitBad == x = 1
BoxBad == [](x < 2)
ActBad == [][x' = x]_x
Mixed == [](x < 2 /\ <>(x >= 0))
MixedAll == \A p \in {1} : [](x < 2 /\ <>(x >= 0))
Live == <>(x = 3)
(* ENABLED B reads F[2], outside the domain of F: TLC stops there, but only *)
(* when a part of a PROPERTY needs the fairness (measured on TLC 1.7.4).     *)
F == [i \in 0 .. 1 |-> i + 1]
B == x >= 2 /\ x' = F[x] /\ y' = y
NextB == Up \/ (x < 2 /\ B) \/ UNCHANGED <<x, y>>
SpecB == Init /\ [][NextB]_<<x, y>> /\ WF_<<x, y>>(Up) /\ WF_x(B)
Inv == x < 5
BoxOk == [](x < 5)
(* IF around primed variables: the walk of section 13 refuses it.            *)
C == IF x >= 2 THEN x' = x + 1 /\ y' = y ELSE UNCHANGED <<x, y>>
NextC == Up \/ (x < 2 /\ x > 5 /\ C) \/ UNCHANGED <<x, y>>
SpecC == Init /\ [][NextC]_<<x, y>> /\ WF_<<x, y>>(Up) /\ WF_x(C)
(* A bounded \A around []P: TLC does not split it out as an invariant; it    *)
(* checks it under fairness, so it holds where BoxBad is violated.           *)
BoxAll == \A p \in {1} : [](x < 2)
=============================================================================
