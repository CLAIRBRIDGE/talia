\* modscope case b2: an operator named Sequences (Sequences == INSTANCE SeqImpl). TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeB2 ----
VARIABLES x
Sequences == INSTANCE ScopeB2SeqImpl
Inv == Sequences!Len(<<1>>) = 42
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
