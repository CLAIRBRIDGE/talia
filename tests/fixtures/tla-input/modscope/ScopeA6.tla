\* modscope case a6: the root's own \o beside Lib's Sequences \o. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeA6 ----
VARIABLES x
a \o b == <<>>
L == INSTANCE ScopeA6Lib
Inv == L!Cat = <<1, 2>> /\ (<<1>> \o <<2>>) = <<>>
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
