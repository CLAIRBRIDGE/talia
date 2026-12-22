---- MODULE CenTmp9 ----
\* Census TMP9: a refinement PROPERTY I!Spec through a named instance.
EXTENDS Naturals
VARIABLE x
I == INSTANCE CenRefM WITH v <- x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
RefSpec == I!Spec
====
