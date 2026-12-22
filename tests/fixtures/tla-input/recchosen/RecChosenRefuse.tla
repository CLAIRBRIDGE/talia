--------------------------- MODULE RecChosenRefuse ---------------------------
(* The neighbours of the chosen-element shrink proof that the import       *)
(* refuses at the call: the removed element need not   *)
(* be in S, so the text does not prove that the recursion ends (TLC: a     *)
(* stack overflow where it does not). One cfg per definition.              *)
EXTENDS Naturals
CONSTANTS Proc, Lead
VARIABLE w
Init == w = [p \in Proc |-> 0]
Next == \E p \in Proc : w[p] < 2 /\ w' = [w EXCEPT ![p] = @ + 1]
OtherSet == LET sum[S \in SUBSET Proc] ==
                  IF S = {} THEN 0
                  ELSE LET p == CHOOSE q \in Proc : TRUE IN w[p] + sum[S \ {p}]
            IN  sum[Proc] >= 0
NotChoose == LET sum[S \in SUBSET Proc] ==
                   IF S = {} THEN 0
                   ELSE LET p == Lead IN w[p] + sum[S \ {p}]
             IN  sum[Proc] >= 0
Branch == LET sum[S \in SUBSET Proc] ==
                IF S = {} THEN 0
                ELSE IF Lead \in S THEN LET p == CHOOSE q \in S : TRUE IN w[p]
                     ELSE LET p == Lead IN w[p] + sum[S \ {p}]
          IN  sum[Proc] >= 0
Braces == LET sum[S \in SUBSET Proc] ==
                IF S = {} THEN 0
                ELSE 1 + sum[S \ {CHOOSE q \in Proc : TRUE}]
          IN  sum[Proc] >= 0
==============================================================================
