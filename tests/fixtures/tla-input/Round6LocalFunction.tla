---- MODULE Round6LocalFunction ----
VARIABLES a, b
M == INSTANCE Round6LocalFunctionMid
Init == a = [i \in {0} |-> 1] /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!MInv
====
