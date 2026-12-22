----------------------------- MODULE RefuseInstSub -----------------------------
(* [A]_I!v in an action: TLC 1.7.4 stops with an error, so it is refused.      *)
EXTENDS Naturals
VARIABLE n
H == INSTANCE MultiModCounter
Init == n = 0
Next == [H!Inc]_H!vars
================================================================================
