------------------------------ MODULE UnsetStep ------------------------------
(* A path of the step formula itself (not an invoked action) that leaves y'  *)
(* unset; never taken (x stays below 5). With any WF or SF in the spec the   *)
(* import keeps the refusal; with none it writes unreachable.                *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Up == x < 2 /\ x' = x + 1 /\ y' = y
Spec == Init /\ [][(x = 5 /\ x' = 0) \/ Up \/ UNCHANGED <<x, y>>]_<<x, y>>
FairSpec == Spec /\ WF_<<x, y>>(Up)
Small == x <= 2
=============================================================================
