---- MODULE CenCon5 ----
\* Census CON5 (Op <- Def for CONSTANT Op(_)): an operator constant CONSTANT F(_) replaced by a definition.
EXTENDS Naturals
CONSTANT F(_)
VARIABLE x
Dbl(n) == (2 * n) % 5
Init == x = 1
Next == x' = F(x)
Inv == x \in 0..4
====
