\* modscope case i2n: a root VARIABLE Nat beside Lib's Naturals Nat. TLC 1.7.4 stops: the identifier Nat is either undefined or not an operator.
---- MODULE ScopeI2n ----
VARIABLES x, Nat
Init == x = 0 /\ Nat = {}
Next == \/ x = 0 /\ x' = 1 /\ Nat' = Nat
        \/ x = 1 /\ x' = 2 /\ Nat' = Nat
        \/ x = 2 /\ x' = 2 /\ Nat' = Nat
L == INSTANCE ScopeI2nLib
Inv == L!Use
====
