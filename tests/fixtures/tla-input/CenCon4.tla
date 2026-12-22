---- MODULE CenCon4 ----
\* Census CON4: a CONSTANT bound to a tuple.
EXTENDS Naturals
CONSTANT T
VARIABLE x
Init == x = T[1]
Next == x' = IF x = T[1] THEN T[2] ELSE T[1]
Inv == x \in {T[1], T[2]}
====
