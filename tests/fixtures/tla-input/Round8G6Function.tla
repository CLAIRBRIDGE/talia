---- MODULE Round8G6Function ----
VARIABLES a, b
M == INSTANCE Round8G6FunctionMid
Init == a = 1 /\ b = 0
Next == UNCHANGED <<a, b>>
Inv == M!F[0] = 0
====
