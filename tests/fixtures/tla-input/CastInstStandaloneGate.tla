---- MODULE CastInstStandaloneGate ----
VARIABLE x
I == INSTANCE CastInstStandaloneGateBase
Init == x = 0
Next == x' = x
Inv == x = 0
====
