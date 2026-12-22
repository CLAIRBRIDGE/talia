---- MODULE JudgeIsolation ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
First == x = 1
Second == CASE x = 1 -> TRUE
Split == Init /\ [][Next]_x
====
