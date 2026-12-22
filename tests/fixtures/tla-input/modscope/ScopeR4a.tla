\* modscope round-4 case r4a: cfg Len <-[ScopeR4aLib] MyLen, where Lib writes its own Len and no module of the model but the root reaches the standard Len. Talia refuses at the cfg line with the one text. TLC 1.7.4: no error, 3 distinct states (it replaces Lib's own Len).
---- MODULE ScopeR4a ----
EXTENDS Naturals, Sequences
VARIABLES x
MyLen(s) == 5
L == INSTANCE ScopeR4aLib
Inv == L!F(<<1>>) = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
