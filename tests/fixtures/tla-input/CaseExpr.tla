------------------------------- MODULE CaseExpr -------------------------------
(* CASE without OTHER in an expression (census CTL3). With Top = 2 an arm     *)
(* holds for each value; with Top = 5 no arm holds for 2, and TLC stops.      *)
EXTENDS Naturals
CONSTANT Top
VARIABLE x
Succ(v) == CASE v < 2 -> v + 1
             [] v = Top -> 0
Init == x = 0
Next == x' = Succ(x)
Inv == x \in 0..2
================================================================================
