------------------------------- MODULE TupDom -------------------------------
(* \A and \E over DOMAIN of a tuple-literal definition. *)
EXTENDS Naturals
VARIABLE x
TA == <<TRUE, TRUE, TRUE>>
TF == <<TRUE, TRUE, FALSE>>
TE == <<FALSE, FALSE, TRUE>>
TN == <<1, 2, 3>>
Init == x = 0
Next == x' = 1 - x
InvAll == \A i \in DOMAIN TA : TA[i]
InvLast == \A i \in DOMAIN TF : TF[i]
InvAny == \E i \in DOMAIN TE : TE[i]
InvNone == \E i \in DOMAIN TF : ~TF[i] /\ i < 3
InvArith == \A i \in DOMAIN TN : TN[i] = i /\ i + x <= 4
=============================================================================
