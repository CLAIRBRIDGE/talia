---- MODULE CastUnusedSibling ----
VARIABLE x
Init == x = 0
Next == x' = x
Inv == LET F(p) == (* @talia: Bool *) 1
           G(q) == F(q)
       IN TRUE
====
