---- MODULE SumKindOtherSet ----
\* A model value of the cfg set P flows into a sum whose one model-value
\* constructor holds the cfg set V: the import does
\* not join the two sets into one enum; it refuses the value with both kinds.
CONSTANTS V, P
\* @talia type W = Val(V) | Num(Int) by kind
\* @talia: W
VARIABLE x
Init == x = CHOOSE p \in P : TRUE
Next == x' = 0
====
