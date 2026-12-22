---------------------------- MODULE LetInst ----------------------------
\* LET I == INSTANCE M.
EXTENDS Naturals
CONSTANT Max
VARIABLE x
Init == x = 0
Step(d) == LET C == INSTANCE LetInstM IN C!Bump(x, d)
Next == \E d \in 1..2 : x' = Step(d)
Inv == x <= Max
Clash(k) == LET C == INSTANCE LetInstM WITH Max <- k IN C!Bump(x, 1)
NextWith == x' = Clash(3)
========================================================================
