\* modscope round-4 case r4c: cfg CONSTANT Nat = {0, 1}, a value for the standard operator Nat that the root reaches. Talia refuses at the cfg line with the one text. TLC 1.7.4: no error, 3 distinct states (it applies the value; the main line drops it and gives a counterexample).
---- MODULE ScopeR4c ----
EXTENDS Naturals
VARIABLES x
Inv == 5 \notin Nat
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
