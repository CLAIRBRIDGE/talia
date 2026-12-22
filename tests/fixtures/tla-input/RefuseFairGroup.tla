--------------------------- MODULE RefuseFairGroup ---------------------------
(* Census TMP4 (aba_asyn_byz): the fairness formula names Step(FALSE), which  *)
(* Next never takes; it is not built from the actions of Next.               *)
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step(flag) == IF flag THEN x' = (x + 1) % 3 ELSE x' = x
Next == Step(TRUE)
Spec == Init /\ [][Next]_x /\ WF_x(Step(FALSE) \/ Step(TRUE))
Inv == x \in 0..2
=============================================================================
