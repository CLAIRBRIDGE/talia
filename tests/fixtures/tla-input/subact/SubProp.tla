------------------------------- MODULE SubProp ------------------------------
(* [A]_v inside a temporal property, not in the next-state relation: the     *)
(* import keeps its refusal there.                                           *)
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = y
Up == [][[x' = x + 1]_y]_x
=============================================================================
