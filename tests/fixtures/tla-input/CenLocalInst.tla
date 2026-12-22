---- MODULE CenLocalInst ----
\* Census (LOCAL D in an instanced module): a LOCAL definition of an instanced module.
EXTENDS Naturals
VARIABLE x
I == INSTANCE CenLocalInstM
Init == x = 0
Next == x' = 1 - x
Inv == x <= I!Pub
====
