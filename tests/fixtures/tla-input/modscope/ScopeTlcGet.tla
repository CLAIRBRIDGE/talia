\* modscope C8, tlc_ops.rs: Lib's TLC TLCGet("level") under the root's own TLCGet: refused as TLCGet.
---- MODULE ScopeTlcGet ----
VARIABLES x
TLCGet(k) == 0
L == INSTANCE ScopeTlcGetLib
Inv == L!Depth
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
