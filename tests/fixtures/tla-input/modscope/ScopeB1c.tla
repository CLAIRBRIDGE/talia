\* modscope case b1c: a CONSTANT _ + _ of Lib with WITH + <- Plus. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeB1c ----
VARIABLES x
Plus(a, b) == 5
L == INSTANCE ScopeB1cLib WITH + <- Plus
Inv == L!Use = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
