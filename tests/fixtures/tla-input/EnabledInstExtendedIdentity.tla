---- MODULE EnabledInstExtendedIdentity ----
EXTENDS EnabledInstAbs
INSTANCE EnabledInstAbs
Init == a = 0 /\ b = 0
Next == a' = 1 - a /\ b' = b
Good == ~Inv
====
