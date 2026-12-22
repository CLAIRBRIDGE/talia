------------------------------ MODULE RecChosen ------------------------------
(* A recursive LET function that removes from its parameter set an element *)
(* that a CHOOSE took from that set, over cfg model values: the size of  *)
(* the set falls by one at each                                            *)
(* call, so the import writes "decreases s.size", which the engine checks  *)
(* at each call. Total: a LET name for the CHOOSE; Count: the CHOOSE in the *)
(* braces, with a condition.                                                *)
EXTENDS Naturals
CONSTANT Proc
VARIABLE w
Init == w = [p \in Proc |-> 0]
Next == \E p \in Proc : w[p] < 2 /\ w' = [w EXCEPT ![p] = @ + 1]
Total == LET sum[S \in SUBSET Proc] ==
               IF S = {} THEN 0
               ELSE LET p == CHOOSE q \in S : TRUE
                    IN  w[p] + sum[S \ {p}]
         IN  sum[Proc]
Count == LET cnt[S \in SUBSET Proc] ==
               IF S = {} THEN 0 ELSE 1 + cnt[S \ {CHOOSE q \in S : q \in Proc}]
         IN  cnt[Proc]
Bounded == Total <= 6 /\ Count = 3
Small == Total < 4
==============================================================================
