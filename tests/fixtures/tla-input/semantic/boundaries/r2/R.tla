---- MODULE R ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
I == INSTANCE L WITH C <- []TRUE
Inv == x = 0
====
