---- MODULE CastInst ----
CONSTANT Data
VARIABLE x
I == INSTANCE CastInstBase WITH S <- Data, x <- x
Init == I!Init
Next == I!Next
Inv == I!Inv
====
