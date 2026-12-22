-------------------------------- MODULE RecFun --------------------------------
(* Recursive LET function definitions (census OP8): each becomes a Talia     *)
(* recursive fn that takes the names it reads, with requires x \in S.        *)
EXTENDS Naturals, Sequences, FiniteSets
VARIABLE q
Init == q = <<>>
Next == Len(q) < 3 /\ \E k \in 1..3 : q' = Append(q, k)
Sum == LET f[i \in 0..Len(q)] == IF i = 0 THEN 0 ELSE q[i] + f[i - 1]
       IN  f[Len(q)]
Maximum(S) == LET Max[T \in SUBSET S] ==
                    IF T = {} THEN 0
                    ELSE LET n == CHOOSE n \in T : TRUE
                             rmax == Max[T \ {n}]
                         IN  IF n >= rmax THEN n ELSE rmax
              IN  Max[S]
PermSeqs(S) == LET perms[ss \in SUBSET S] ==
                     IF ss = {} THEN { << >> }
                     ELSE LET ps == [x \in ss |-> {Append(sq, x) : sq \in perms[ss \ {x}]}]
                          IN  UNION {ps[x] : x \in ss}
               IN  perms[S]
Range == {q[i] : i \in 1..Len(q)}
SumBound == Sum <= 9
MaxIsMax == \A i \in 1..Len(q) : q[i] <= Maximum(Range)
Perms == Cardinality(PermSeqs(Range)) \in {1, 2, 6}
SumSmall == Sum < 7
================================================================================
