------------------------------- MODULE LaterMods -------------------------------
(* Modules after the first one of the file, extended and instanced. The     *)
(* pinned 1.8 build of TLC reads them (braf); TLC 1.7.4 does not: the import *)
(* warns, and the test judges it with the pinned 1.8 build.                  *)
EXTENDS Naturals, LaterModsLimit
VARIABLE n
H == INSTANCE LaterModsCounter WITH c <- n
Init == n = 0
Next == H!Inc
Inv == n <= Limit
================================================================================
------------------------------ MODULE LaterModsLimit ---------------------------
Limit == 3
================================================================================
----------------------------- MODULE LaterModsCounter --------------------------
EXTENDS Naturals
VARIABLE c
Inc == c < 3 /\ c' = c + 1
================================================================================
