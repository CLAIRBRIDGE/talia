---- MODULE CenNatRepl ----
\* Census CON5 (Op <- Def for the standard operator Nat): the standard operator Nat replaced by a finite definition.
EXTENDS Naturals
VARIABLE x
MCNat == 0..3
Init == x = 0
Next == \E n \in Nat : n = x + 1 /\ x' = n
Inv == x \in Nat
====
