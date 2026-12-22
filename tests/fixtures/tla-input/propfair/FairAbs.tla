---- MODULE FairAbs ----
EXTENDS Naturals
VARIABLES a, b
Flip == a' = 1 - a
Stay == a' = a
Loose == a' \in {a, 1}
Order == a' = 1 /\ b' = a' /\ b' = b
AnyOrder == a' \in {0,1} /\ b' \in {a'} /\ b' = b
Repeat == a' = 2 /\ a' = 1
RepeatMember == a' = 1 /\ a' \in {0,2}
Branches == (a' = 0 /\ FALSE) \/ a' = 1
Exists == \E k \in {0,1} : a' = k /\ a' = 1
A(k) == a' = k
PConst == WF_a(Flip)
PStay == WF_a(Stay) /\ SF_a(Stay)
PStep == WF_a(Loose)
POrder == WF_<<a,b>>(Order)
PAnyOrder == WF_<<a,b>>(AnyOrder)
PRepeat == WF_a(Repeat)
PRepeatMember == WF_a(RepeatMember)
PBranches == WF_a(Branches)
PExists == WF_a(Exists)
PAll == \A k \in {0,1} : WF_a(A(k))
PAny == \E k \in {0,1} : WF_a(A(k))
PEmptyAll == \A k \in {} : WF_a(A(k))
PEmptyAny == \E k \in {} : WF_a(A(k))
Early == b' = a' /\ a' = 1
PEarly == WF_<<a,b>>(Early)
====
