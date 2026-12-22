---- MODULE CastAliasTargetControl ----
VARIABLE x
X == x
Init == x = 0
Next == X' = 1
Inv == x \in {0, 1}
====
