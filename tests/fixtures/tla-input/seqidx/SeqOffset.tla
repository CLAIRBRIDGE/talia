------------------------------ MODULE SeqOffset ------------------------------
(* s[i + d] with i \in a..(Len(s) - c), a + d >= 1 and d <= c.                  *)
EXTENDS Naturals, Sequences
VARIABLE x
Paths == {<<>>, <<1>>, <<2, 1>>, <<1, 2, 2>>}
Sorted(p) == \A i \in 1..(Len(p) - 1) : p[i] <= p[i + 1]
Steps(p) == \A i \in 2..Len(p) : p[i - 1] <= p[i]
Zero(p) == \A i \in 0..(Len(p) - 1) : p[i + 1] > 0
Over(p) == \A i \in 1..Len(p) : p[i] <= p[i + 1]
Init == x \in {1, 2}
Next == x' = 3 - x
InvTrue == \E p \in Paths : Sorted(p) /\ Steps(p) /\ Zero(p) /\ Len(p) = 3
InvFalse == \A p \in Paths : Sorted(p)
InvStop == Over(<<1, 2>>)
=============================================================================
