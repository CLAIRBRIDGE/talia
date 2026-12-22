\* modscope case p: an unnamed INSTANCE of a module with LOCAL INSTANCE Sequences; the root defines Len. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeP ----
VARIABLES x
Len(s) == 0
INSTANCE ScopePLib
Inv == F(<<1>>) = 1 /\ Len(<<1>>) = 0
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
