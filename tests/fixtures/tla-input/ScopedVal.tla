---------------------------- MODULE ScopedVal ----------------------------
\* A cfg value scoped to an instanced module: None = [ScopedValM]NoVal.
CONSTANTS S, NoVal
VARIABLE x
I == INSTANCE ScopedValM
Init == I!Init
Next == I!Next
Inv == x \in S \cup {NoVal}
==========================================================================
