\* modscope case c7c: the cfg replaces Len of Sequences, which the root extends. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeC7c ----
EXTENDS Sequences
VARIABLES x
MyLen(s) == 5
L == INSTANCE ScopeC7cLib
Inv == L!F(<<1>>) = 5 /\ Len(<<1>>) = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
