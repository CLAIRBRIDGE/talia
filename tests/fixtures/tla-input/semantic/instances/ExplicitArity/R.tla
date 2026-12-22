---- MODULE R ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Op(a, b) == a
INSTANCE L WITH Op <- Op
Inv == x = 0
====
