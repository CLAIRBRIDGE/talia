------------------------------- MODULE InitSet --------------------------------
(* An Init with a test and a disjunction (census ACT2): the import chooses the *)
(* initial state from the set of tuples that TLC's reading of Init gives.      *)
EXTENDS Naturals
CONSTANT Unknown
VARIABLES light, count
Init == /\ count \in 0..3
        /\ count # 2
        /\ \/ Unknown /\ light \in {"off", "on"}
           \/ ~Unknown /\ light = "off"
Next == /\ count < 3
        /\ count' = count + 1
        /\ UNCHANGED light
Typed == light \in {"off", "on"} /\ count \in 0..3
================================================================================
