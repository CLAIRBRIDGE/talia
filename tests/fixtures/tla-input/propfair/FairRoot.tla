---- MODULE FairRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Abs == INSTANCE FairAbs WITH a <- 0, b <- 0
Plain == Init /\ [][Next]_x
Fair == Init /\ [][Next]_x /\ WF_x(Next)
PConst == Abs!PConst
PStay == Abs!PStay
PStep == Abs!PStep
POrder == Abs!POrder
PAnyOrder == Abs!PAnyOrder
PRepeat == Abs!PRepeat
PRepeatMember == Abs!PRepeatMember
PBranches == Abs!PBranches
PExists == Abs!PExists
PAll == Abs!PAll
PAny == Abs!PAny
PEmptyAll == Abs!PEmptyAll
PEmptyAny == Abs!PEmptyAny
PEarly == Abs!PEarly
====
