\* modscope merge-gate case gs1n: gs1 without the instance: cfg Len <-[ScopeGs1n] MyLen, no other Len in the spec; the replacement applies. Talia refuses at the cfg line (a scoped form of a reached standard operator). TLC 1.7.4: no error, 3 distinct states.
---- MODULE ScopeGs1n ----
EXTENDS Naturals, Sequences
VARIABLES x
MyLen(s) == 5
Inv == Len(<<1>>) = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
