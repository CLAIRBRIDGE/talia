-------------------------- MODULE SeqOffsetRefuse --------------------------
(* Refused: one past the end, the index 0, i - 1 from 1. TLC                   *)
(* stops in each.                                                              *)
EXTENDS Naturals, Sequences
VARIABLE x
Paths == {<<>>, <<1>>, <<2, 1>>}
Init == x \in {1, 2}
Next == x' = 3 - x
InvOver == \E p \in Paths : \A i \in 1..Len(p) : p[i] <= p[i + 1]
InvIndexZero == \E p \in Paths : \A i \in 0..Len(p) : p[i] > 0
InvMinus == \E p \in Paths : \A i \in 1..Len(p) : p[i - 1] >= 0
=============================================================================
