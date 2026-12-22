---- MODULE NdJsonLine ----
\* ndJsonSerialize as a line of an action: TRUE, no state changes; dropped with a warning.
\* TLC 1.7.4 cannot load Json; the pinned 1.8 build judges. ndJsonSerialize needs
\* a sequence: with a record TLC stops ("should be a sequence") and Talia goes on.
EXTENDS Naturals, Json
VARIABLE x
Init == x = 0
Next == /\ x' = (x + 1) % 3
        /\ ndJsonSerialize("NdJsonLine.json", <<[now |-> x, next |-> x']>>)
Small == x < 3
Tiny == x < 2
====
