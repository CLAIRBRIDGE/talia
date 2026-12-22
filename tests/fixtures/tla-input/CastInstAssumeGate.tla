---- MODULE CastInstAssumeGate ----
VARIABLE x
I == INSTANCE CastInstAssumeGateBase
Init == x = 0
Next == x' = x
Inv == x = 0
====
