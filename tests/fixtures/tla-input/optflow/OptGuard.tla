---- MODULE OptGuard ----
(* The stop built-in in an action guard: TLC stops when                   *)
(* Next tests the model value in SUBSET {1, 2} at the initial state.      *)
EXTENDS Integers
CONSTANT NoSet
VARIABLE q
Init == q = NoSet
Next == q \in SUBSET {1, 2} /\ q' = {1}
Small == q = NoSet \/ q = {1}
====
