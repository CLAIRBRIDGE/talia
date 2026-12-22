---- MODULE CenChooseNone ----
\* Census CH4: the no-value idiom CHOOSE v : v \notin S with a cfg value.
EXTENDS Naturals
CONSTANT Vals
VARIABLE x
NoVal == CHOOSE v : v \notin Vals
Init == x = NoVal
Next == \E v \in Vals : x' = v
Inv == x \in Vals \cup {NoVal}
====
