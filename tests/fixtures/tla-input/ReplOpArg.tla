---- MODULE ReplOpArg ----
\* An operator with an operator parameter, replaced by the cfg: each call is
\* expanded with the body of the target.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
IsOne(v) == v = 1
Pick(P(_)) == P(1)
MCPick(P(_)) == P(2)
Inv == x >= 0 /\ Pick(IsOne)
====
