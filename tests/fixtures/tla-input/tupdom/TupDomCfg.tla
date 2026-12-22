------------------------------ MODULE TupDomCfg ------------------------------
(* Not rewritten: the cfg names the tuple (T <- U); the TY5 refusal stays.     *)
EXTENDS Naturals
VARIABLE x
T == <<TRUE, TRUE>>
U == <<TRUE, FALSE>>
Init == x = 0
Next == x' = 1 - x
Inv == \A i \in DOMAIN T : T[i]
=============================================================================
