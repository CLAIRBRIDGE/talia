------------------------------ MODULE SeqFirst ------------------------------
(* s[1] and s[Len(s)] after a length test read before them.                    *)
EXTENDS Naturals, Sequences
VARIABLE x
Paths == {<<>>, <<1>>, <<2, 2>>, <<2, 1>>, <<1, 2, 2>>}
Starts(p, m) == Len(p) > 0 /\ p[1] = m
Ends(p, m) == 0 < Len(p) /\ p[Len(p)] = m
Both(p, m) == p # <<>> => (p[1] = m /\ p[Len(p)] = m)
Then(p, m) == IF Len(p) >= 1 THEN p[1] = m ELSE FALSE
ElseRead(p) == IF Len(p) > 0 THEN TRUE ELSE p[1] = 1
Init == x \in {1, 2}
Next == x' = 3 - x
InvTrue == \E p \in Paths : Starts(p, x) /\ Ends(p, x) /\ Both(p, x) /\ Then(p, x)
InvFalse == \E p \in Paths : Starts(p, x) /\ Len(p) = 3
InvStop == ElseRead(<<>>)
=============================================================================
