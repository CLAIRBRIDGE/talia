---- MODULE CastUnusedSiblingControl ----
VARIABLE x
Init == x = 0
Next == x' = x
Inv == LET F(p) == 1
           G(q) == F(q)
       IN TRUE
====
