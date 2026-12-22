------------------------------ MODULE FoldChanged ------------------------------
(* SumFunctionOnSet of the shipped Functions module reaches MapThenFoldSet  *)
(* of Folds, which this folder also has (committee item C9).                *)
EXTENDS Naturals, Functions
VARIABLE c
Init == c = [n \in {1, 2} |-> 0]
Next == \E n \in {1, 2} : c[n] < 2 /\ c' = [c EXCEPT ![n] = @ + 1]
Inv == SumFunctionOnSet(c, {1, 2}) <= 4
================================================================================
