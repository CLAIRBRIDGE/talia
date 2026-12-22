\* modscope case b1b: an operator parameter _ + _. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeB1b ----
VARIABLES x
P5(a, b) == 5
Twice(_ + _, a) == a + a
Inv == Twice(P5, 1) = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
