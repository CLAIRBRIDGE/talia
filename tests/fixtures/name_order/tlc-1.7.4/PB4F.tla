---- MODULE PB4F ----
\* Probe PB4F: as PB4E, but the nested module PB4FR starts with the same list
\* as the root. Written prediction: printed {"a b", "b c"} (forced).
EXTENDS Integers, TLC
TaliaNameOrder == <<"a b", "b c">>
VARIABLES v
R == INSTANCE PB4FR
Init == v = 0
Next == v' = v
ASSUME PrintT({"b c", "a b"})
ASSUME R!Words # <<>>
====
