\* modscope case c7a: a root CONSTANT Len beside Lib's Sequences Len. TLC 1.7.4: no error, 3 distinct states. Talia refuses at the cfg line: a value for a reached standard operator is not imported.
---- MODULE ScopeC7a ----
CONSTANT Len
VARIABLES x
L == INSTANCE ScopeC7aLib
Inv == L!F(<<1>>) = 1
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
