---- MODULE TlcInst ----
\* TLCSet through a named INSTANCE of TLC.
EXTENDS Naturals
VARIABLE x
T == INSTANCE TLC
Init == x = 0
Next == x' = (x + 1) % 3 /\ T!TLCSet(1, x)
====
