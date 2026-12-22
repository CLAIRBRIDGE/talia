-------------------------------- MODULE EngBound --------------------------------
(* One holding and one violated invariant, for the engines of the check.      *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Inc == x < 3 /\ x' = x + 1 /\ y' = y
Swap == x > 0 /\ y' = x /\ x' = x
Next == Inc \/ Swap
Safe == x \in 0..3
Small == y < 1
================================================================================
