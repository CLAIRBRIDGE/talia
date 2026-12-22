---- MODULE R ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
I == INSTANCE L
I == INSTANCE M
Inv == I!Good /\ I!Other = 1
====
