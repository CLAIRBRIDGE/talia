---- MODULE SumKind ----
\* A sum type by kind: loc is a floor (an integer) or a
\* car (a model value of Car). TLC compares an integer with an untyped model value
\* as FALSE, and the import compares AtFloor(1) with InCar(c1) as False.
EXTENDS Integers
CONSTANTS Car
\* @talia type Location = AtFloor(Int) | InCar(Car)
\* @talia: Location
VARIABLE loc
Init == loc = 1
Up == loc \in 1..2 /\ loc' = loc + 1
Board == loc = 3 /\ \E c \in Car : loc' = c
Leave == loc \in Car /\ loc' = 1
Next == Up \/ Board \/ Leave
Placed == loc \in 1..3 \/ loc \in Car
NotTwo == loc # 2
Low == loc \in 1..3 => loc < 4
Bad == loc + 0 < 4
====
