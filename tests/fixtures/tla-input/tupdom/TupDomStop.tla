----------------------------- MODULE TupDomStop -----------------------------
(* TLC computes the whole tuple before DOMAIN: the second element stops TLC,   *)
(* although the first is FALSE.                                                *)
EXTENDS Naturals
VARIABLE x
TS == <<x > 5, 1 \div x = 1>>
Init == x = 0
Next == x' = 1 - x
Inv == \A i \in DOMAIN TS : TS[i]
=============================================================================
