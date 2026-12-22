------------------------------ MODULE VacuousFair ------------------------------
(* Fairness under a quantifier whose name the action does not read            *)
(* (SingleLaneBridge: \A car \in Cars : WF_vars(EnterBridge)); Ids is not     *)
(* empty, so it is the plain WF_vars(Tick).                                    *)
EXTENDS Naturals
CONSTANT Procs
Ids == Procs \cup {}
VARIABLE x
vars == <<x>>
Init == x = 0
Tick == x < 2 /\ x' = x + 1
Next == \E p \in Ids : Tick
Spec == Init /\ [][Next]_vars /\ \A p \in Ids : WF_vars(Tick)
Reaches == <>(x = 2)
================================================================================
