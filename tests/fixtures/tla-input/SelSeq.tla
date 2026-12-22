--------------------------------- MODULE SelSeq --------------------------------
(* SelectSeq with an operator name, a LET name or a LAMBDA as its test:      *)
(* the Talia list filter [x in s | p].                                         *)
EXTENDS Naturals, Sequences
VARIABLE log
IsOdd(k) == k % 2 = 1
Init == log = <<>>
Next == Len(log) < 3 /\ \E k \in 1..2 : log' = Append(log, k)
OddsAreOnes == LET odds == SelectSeq(log, IsOdd) IN \A i \in 1..Len(odds) : odds[i] = 1
Evens == Len(SelectSeq(log, LAMBDA k : k % 2 = 0)) <= 2
NotOne(m) == LET keep(c) == c # m IN SelectSeq(log, keep)
TwosKept == Len(NotOne(1)) = Len(SelectSeq(log, LAMBDA k : k = 2))
================================================================================
