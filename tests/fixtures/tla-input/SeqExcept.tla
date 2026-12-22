------------------------------- MODULE SeqExcept -------------------------------
(* EXCEPT on a sequence, with @ and with a position outside 1..Len(s), which   *)
(* leaves the sequence as it is.                                               *)
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<0, 0>>
Next == \E i \in 1..3 : s' = [s EXCEPT ![i] = (@ + 1) % 2]
Ok == Len(s) = 2 /\ \A i \in 1..2 : s[i] \in {0, 1}
================================================================================
