---- MODULE CenInstExt ----
\* Census (an instanced module that EXTENDS a non-standard module): a named instance of a module that extends a folder module.
EXTENDS Naturals
VARIABLE x
I == INSTANCE CenInstExtM
Init == x = 0
Next == x' = 1 - x
Inv == I!Twice(x) <= I!Top
====
