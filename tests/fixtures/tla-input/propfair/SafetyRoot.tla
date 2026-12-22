---- MODULE SafetyRoot ----
EXTENDS Naturals
VARIABLE x
InitGood == x = 0
InitBad == x = 1
PassNext == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = 1)
BadNext == (x = 0 /\ x' = 2) \/ (x = 2 /\ x' = 2)
Good == InitGood /\ [][PassNext]_x /\ WF_x(PassNext)
BadInit == InitBad /\ [][PassNext]_x /\ WF_x(PassNext)
BadStep == InitGood /\ [][BadNext]_x /\ WF_x(BadNext)
Abs == INSTANCE SafetyAbs WITH a <- x
P == Abs!Spec
====
