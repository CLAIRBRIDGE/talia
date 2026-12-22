------------------------------ MODULE TupL ------------------------------
(* A parameter T, read through DOMAIN (TupHide.tla).                 *)
EXTENDS Naturals
AllSmall(T) == \A i \in DOMAIN T : i < 3
=============================================================================
