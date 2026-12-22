---- MODULE R ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
I == INSTANCE M
I == INSTANCE L
Inv == ~I!Good /\ I!Other = 1
====
