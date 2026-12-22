---- MODULE StrengthRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x = 0 /\ x' = 1) \/ (x = 1 /\ x' = 0)
Abs == INSTANCE StrengthAbs WITH a <- x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
PW == Abs!Weak
PS == Abs!Strong
====
