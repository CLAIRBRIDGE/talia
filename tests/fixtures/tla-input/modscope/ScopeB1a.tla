\* modscope case b1a: a LET definition of +. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeB1a ----
VARIABLES x
Inv == LET a + b == 5 IN 1 + 1 = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
