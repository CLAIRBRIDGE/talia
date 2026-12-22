---- MODULE ErrOrder ----
\* TLC's own errors (an index out of range, a divisor 0, Head of <<>>) at places
\* that neither TLC nor the import reaches: an index bound by 1..Len(q), integers
\* visited in the same order, a value written before plain writes only, and
\* floor division by a negative divisor.
EXTENDS Integers, Sequences
VARIABLES x, q
Init == x = 0 /\ q = <<1, 2>>
Next == \/ x' = 1 - x /\ q' = q
        \/ /\ x > 5
           /\ q' = Tail(Tail(Tail(q)))
           /\ \/ x' = 0
              \/ x' = 1
IdxRange == x >= 0 /\ \A s \in {"zeta", "alpha"} : \A i \in 1..Len(q) : q[i] > 0
IntDiv == x >= 0 /\ \A i \in 0..2 : i = 0 \/ 6 \div i >= 0
Floor == (x - 3) \div (0 - 2) = 1 /\ 7 \div (x - 2) \in {0 - 4, 0 - 7}
Neg == 7 \div (x - 2) > 0
====
