---- MODULE PB3 ----
\* Probe PB3: can a scenario string leave the cfg, so that the forcing
\* definition decides its rank? The cfg binds K <- KV (an operator of the
\* module) in place of K = "zp".
\* Written prediction: the cfg substitution interns no string; "zp" ranks at
\* the field name zp of the definition, after aq: D1 "aq". (With K = "zp" in
\* the cfg, PB1 B7 gave "zp".)
EXTENDS Integers, TLC
TaliaNameOrder == <<[aq |-> TRUE], [zp |-> TRUE]>>
CONSTANT K
KV == "zp"
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT(<<"D1", CHOOSE s \in {"aq", K} : TRUE>>)
====
