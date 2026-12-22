---- MODULE MvoScoped ----
\* The order of model values. MvoScoped.cfg names b first, in the scoped line
\*
\* None = [MvoScopedM]b: TLC 1.7.4 orders S as b, a, the CHOOSE gives b, x stays
\* b, and Stays holds (1 state). Before the repair the import counted the scoped
\* line after S = {a, b} and picked a (Stays violated). MvoScopedOk.cfg writes
\* the scoped line after S: the order is a, b, and Stays is violated.
CONSTANT S
VARIABLE x
I == INSTANCE MvoScopedM
Init == x = I!None
Next == x' = CHOOSE s \in S : TRUE
Stays == x = I!None
====
