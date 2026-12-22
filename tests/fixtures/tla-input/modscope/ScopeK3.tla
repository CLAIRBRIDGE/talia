\* modscope case k3: a root binder Len around a Lib operator with an operator parameter. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeK3 ----
VARIABLES x
Id(s) == 1
L == INSTANCE ScopeK3Lib
Inv == \A Len \in {7} : L!Ap(Id, <<1>>) = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
