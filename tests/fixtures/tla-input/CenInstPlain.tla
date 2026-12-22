---- MODULE CenInstPlain ----
\* Census (a plain INSTANCE inside an instanced module), INST1: a plain INSTANCE inside a named instance.
EXTENDS Naturals
VARIABLE x
I == INSTANCE CenInstPlainM
Init == x = 0
Next == x' = 1 - x
Inv == I!Quad(x) <= 4
====
