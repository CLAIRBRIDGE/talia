---- MODULE ReduceRoot ----
EXTENDS TLC
CONSTANTS S, K
VARIABLE x
Init == x \in S
Next == x' \in S
Abs == INSTANCE ReduceAbs WITH a <- x
Spec == Init /\ [][Next]_x /\ WF_x(x' = K)
P == Abs!P
Zero == 0
Sym == Permutations(S)
====
