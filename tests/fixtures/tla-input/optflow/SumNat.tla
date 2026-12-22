---- MODULE SumNat ----
(* A declared sum tested against Nat: the import *)
(* refuses; it writes no Option test for a sum.                           *)
EXTENDS Integers
CONSTANT Car
VARIABLE loc
Init == loc = 1
Next == \/ loc' = 1
        \/ \E c \in Car : loc' = c
InNat == loc \in Nat
====
