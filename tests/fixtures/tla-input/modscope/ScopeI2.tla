\* modscope case i2: a root VARIABLE Len beside Lib's Sequences Len. TLC 1.7.4 stops: the identifier Len is either undefined or not an operator.
---- MODULE ScopeI2 ----
VARIABLES x, Len
L == INSTANCE ScopeI2Lib
Init == x = 0 /\ Len = 7
Next == \/ x = 0 /\ x' = 1 /\ Len' = Len
        \/ x = 1 /\ x' = 2 /\ Len' = Len
        \/ x = 2 /\ x' = 2 /\ Len' = Len
Inv == L!F(<<1>>) = 1
====
