----------------------------- MODULE ParamRecLib -----------------------------
(* A RECURSIVE definition that reads the parameter K (refused).               *)
EXTENDS Naturals
CONSTANT K
RECURSIVE Down(_)
Down(n) == IF n = 0 THEN K ELSE Down(n - 1)
Top == Down(2)
=============================================================================
