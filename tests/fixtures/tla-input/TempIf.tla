-------------------------------- MODULE TempIf ---------------------------------
(* IF on the initial state with temporal branches (CoffeeCan's                 *)
(* TerminationHypothesis): read as (c => A) /\ (~c => B).                      *)
EXTENDS Naturals
CONSTANT Start
VARIABLE x
Init == x = Start
Next == x > 0 /\ x' = x - 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Ends == IF x % 2 = 0 THEN <>(x = 0) ELSE <>(x = 1)
Wrong == IF x % 2 = 0 THEN <>(x = 1) ELSE [](x > 0)
================================================================================
