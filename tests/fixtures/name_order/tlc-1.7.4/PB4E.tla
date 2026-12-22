---- MODULE PB4E ----
\* Probe PB4E (nested module, as the backend's refinement module): the
\* instanced module PB4ER writes "b c" then "a b"; the root's definition writes
\* "a b" then "b c". Written prediction: the semantic pass is post-order, so
\* PB4ER's strings come first: printed {"b c", "a b"}.
EXTENDS Integers, TLC
TaliaNameOrder == <<"a b", "b c">>
VARIABLES v
R == INSTANCE PB4ER
Init == v = 0
Next == v' = v
ASSUME PrintT({"a b", "b c"})
ASSUME R!Words # <<>>
====
