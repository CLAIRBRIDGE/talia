--------------------------------- MODULE Inst ---------------------------------
(* A named instance with substitutions (B!Init, B!Next, B!InRange), a plain    *)
(* INSTANCE whose parameters are the names of this module, and a user infix   *)
(* operator symbol. InstScoped.cfg replaces Step of InstBase by Two.           *)
EXTENDS Naturals
CONSTANT Max
VARIABLES n, m
B == INSTANCE InstBase WITH Limit <- Max, count <- n
INSTANCE InstHelp
a \oplus b == (a + b) % 3
Two == 2
Init == B!Init /\ m = 0
Next == \/ B!Next /\ UNCHANGED m
        \/ m < 1 /\ m' = m + 1 /\ UNCHANGED n
Ok == B!InRange /\ m \in {0, 1}
Wrap == (n \oplus m) < 3 /\ Below
================================================================================
