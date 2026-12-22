------------------------------ MODULE ConstAssume ------------------------------
(* A model with no VARIABLE: the ASSUMEs and one generated *)
(* placeholder state. TLC finds 0 states; the import has 1.                   *)
EXTENDS Naturals, TLC
CONSTANT a
ASSUME 1 + 1 = 2
ASSUME a \in {a}
ASSUME PrintT("the text of PrintT is not printed by the import")
ASSUME Named == \A n \in 1..3 : n * n >= n
================================================================================
