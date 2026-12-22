---- MODULE EnabledInstStrong ----
EXTENDS Naturals
VARIABLE x
Abs == INSTANCE EnabledInstStrongAbs WITH a <- x, b <- x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ Abs!Live
Inv == x \in {0, 1}
====
