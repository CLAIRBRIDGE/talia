\* modscope case e: a WITH value names the root's Helper; Lib has its own Helper. TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeE ----
EXTENDS Naturals
VARIABLES x
Helper == 100
L == INSTANCE ScopeELib WITH c <- Helper
Inv == L!Use = 101 /\ Helper = 100
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
