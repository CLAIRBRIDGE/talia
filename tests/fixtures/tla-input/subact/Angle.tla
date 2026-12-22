------------------------------- MODULE Angle --------------------------------
(* <<A>>_v as a disjunct of the next-state relation: A /\ v' # v. The first  *)
(* disjunct never holds, so x stops at 2 (a deadlock).                       *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ <<x' = x>>_x
        \/ x < 2 /\ x' = x + 1
Inv == x \in 0..2
=============================================================================
