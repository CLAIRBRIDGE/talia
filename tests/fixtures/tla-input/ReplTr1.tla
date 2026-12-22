---- MODULE ReplTr1 ----
\* Rule TR1 reads the type invariant after the cfg substitution: Vals is
\* (0..1) \cup {NoVal}, so last is an Option(Int) with NoVal as None.
EXTENDS Naturals
CONSTANT NoVal
VARIABLE last
Vals == 0..1
MCVals == (0..1) \cup {NoVal}
TypeOK == last \in Vals
Init == last = NoVal
Next == last' = IF last = NoVal THEN 0 ELSE NoVal
Inv == last = NoVal \/ last + 1 > 0
====
