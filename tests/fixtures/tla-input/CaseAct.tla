------------------------------- MODULE CaseAct -------------------------------
(* CASE without OTHER in an action (census CTL3). With Top = 2 an arm holds  *)
(* in each state; with Top = 5 no arm holds at x = 2, and TLC stops there.   *)
EXTENDS Naturals
CONSTANT Top
VARIABLE x
Init == x = 0
Next == CASE x < 2 -> x' = x + 1
          [] x = Top -> x' = 0
Inv == x \in 0..2
================================================================================
