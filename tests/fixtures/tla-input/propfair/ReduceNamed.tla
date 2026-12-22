---- MODULE ReduceNamed ----
\* ReduceRoot with its SPEC fairness on a named action of Next, so that the
\* import reaches the VIEW and SYMMETRY gates of WF/SF inside a PROPERTY.
EXTENDS TLC
CONSTANTS S, K
VARIABLE x
Init == x \in S
Move == x' \in S
Pick == x' = K
Next == Move \/ Pick
Abs == INSTANCE ReduceAbs WITH a <- x
Spec == Init /\ [][Next]_x /\ WF_x(Pick)
P == Abs!P
Zero == 0
Sym == Permutations(S)
====
