-------------------------------- MODULE Refine --------------------------------
(* PROPERTY formulas with state-level conjuncts (checked on initial states    *)
(* only) and [][A]_v conjuncts (checked on each step), as a refinement is.    *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Start == x = 0
Mono == x = 0 /\ [][x' > x]_x
Bad == x = 0 /\ [][x' = x + 2]_x
NotStart == x = 1
================================================================================
