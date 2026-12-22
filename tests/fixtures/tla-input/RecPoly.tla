---- MODULE RecPoly ----
\* Census X:record-polymorphic-operator: one operator reads a field of records of
\* two field sets (the rule of one value with several shapes, extended
\* to operator parameters). RecPolyStop.cfg: the
\* operator reads a field that one shape lacks: TLC stops there.
EXTENDS Naturals
VARIABLE r, s
GetA(m) == m.a
GetB(m) == m.b
Init == r = [a |-> 0] /\ s = [a |-> 1, b |-> 2]
Next == r' = [a |-> GetA(s)] /\ s' = [s EXCEPT !.a = (GetA(r) + 1) % 3]
Inv == GetA(r) <= 2 /\ GetA(s) <= 2 /\ GetB(s) = 2
InvStop == GetB(s) = 2 /\ GetB(r) = 2
====
