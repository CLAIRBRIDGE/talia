\* modscope case d: the root and Lib extend two modules that define Op differently. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeD ----
EXTENDS ScopeDX
VARIABLES x
L == INSTANCE ScopeDLib
Inv == L!Use = 1 /\ Op = 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
