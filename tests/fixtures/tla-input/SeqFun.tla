-------------------------------- MODULE SeqFun --------------------------------
(* Functions on 1..n used as sequences: [1..N -> S] in Init and              *)
(* [i \in 1..n |-> e] in Next, with Len and q[i].                           *)
EXTENDS Naturals, Sequences
CONSTANT N
VARIABLE q
Init == q \in [1..N -> 0..1]
Next == /\ Len(q) > 0
        /\ q' = [i \in 1..(Len(q) - 1) |-> q[i + 1]]
TypeOK == q \in Seq(0..1) /\ Len(q) <= N
Bits == \A i \in 1..Len(q) : q[i] \in {0, 1}
Full == q \in [1..N -> 0..1] \/ Len(q) < N
================================================================================
