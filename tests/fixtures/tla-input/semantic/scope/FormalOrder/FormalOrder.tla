---- MODULE FormalOrder ----
F(a) == a
a == 0
VARIABLE x
Init == x = F(a)
Next == UNCHANGED x
Inv == x = 0
====
