---------------------------- MODULE FairRoutes ------------------------------
(* WF_x(A) with A reached by the next-state relation through one route each:  *)
(* IF, CASE, a definition with a guard (refused), and a definition that is a  *)
(* disjunction (taken: Next takes A wherever A alone is enabled).             *)
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == x >= 2 /\ x < 3 /\ x' = x + 1 /\ y' = y
Up == x < 2 /\ x' = x + 1 /\ y' = y
NextIf == Up \/ (IF x < 2 THEN A ELSE UNCHANGED vars) \/ UNCHANGED vars
NextCase == Up \/ (CASE x < 2 -> A [] OTHER -> UNCHANGED vars) \/ UNCHANGED vars
GuardA == x < 2 /\ A
NextDef == Up \/ GuardA \/ UNCHANGED vars
Both == Up \/ A
NextOr == Both \/ UNCHANGED vars
SpecIf == Init /\ [][NextIf]_vars /\ WF_vars(Up) /\ WF_x(A)
SpecCase == Init /\ [][NextCase]_vars /\ WF_vars(Up) /\ WF_x(A)
SpecDef == Init /\ [][NextDef]_vars /\ WF_vars(Up) /\ WF_x(A)
SpecOr == Init /\ [][NextOr]_vars /\ WF_vars(Up) /\ WF_x(A)
Live == <>(x = 3)
=============================================================================
