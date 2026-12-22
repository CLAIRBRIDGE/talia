---- MODULE DynamicRoot ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Map0 == [i \in {0} |-> 0]
Abs == INSTANCE FormsAbs WITH a <- x, b <- 0, f <- Map0
Plain == Init /\ [][Next]_x
PDynamicExists == Abs!PDynamicExists
PFamilyState == Abs!PFamilyState
====
