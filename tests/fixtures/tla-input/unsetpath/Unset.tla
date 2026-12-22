------------------------------- MODULE Unset --------------------------------
(* A path that never sets y', as in cf1s-folklore/cf1s_folklore.tla:54: the  *)
(* THEN branch of Step tests x' and leaves y' unset. TLC stops with an error *)
(* only when such a path is taken to its end; a false test on it, before or  *)
(* after the branch, ends the path first.                                    *)
EXTENDS Naturals
CONSTANTS Top, Hit, Block
VARIABLES x, y
Init == x = 0 /\ y = 0
Step == /\ x' = (x + 1) % 4
        /\ IF x = Top THEN x' = Hit ELSE y' = y
        /\ x # Top \/ y >= Block
Bump == y < 2 /\ y' = y + 1 /\ x' = x
Next == Step \/ Bump
Inv == y \in 0..2
Low == y < 2
=============================================================================
