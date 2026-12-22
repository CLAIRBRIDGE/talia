--------------------------------- MODULE SubSeq --------------------------------
(* SubSeq(s, m, n) as the list of the reads s[i] for i in m..n: << >> when     *)
(* m > n, and a read out of range where TLC stops with an error.               *)
EXTENDS Naturals, Sequences
VARIABLE log
Init == log = <<>>
Next == Len(log) < 3 /\ \E k \in 1..2 : log' = Append(log, k)
Drop(s, i) == SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))
DropKeeps == \A i \in 1..Len(log) : Len(Drop(log, i)) = Len(log) - 1
Rest == Len(log) >= 1 => SubSeq(log, 2, Len(log)) = Tail(log)
Empty == SubSeq(log, 3, 2) = <<>>
NoTwoTwo == Len(log) < 2 \/ SubSeq(log, 1, 2) # <<2, 2>>
================================================================================
