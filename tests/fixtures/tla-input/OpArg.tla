---------------------------------- MODULE OpArg --------------------------------
(* Operator arguments (CigaretteSmokers' ChooseOne(S, P(_)) with a LAMBDA, or *)
(* with an operator name) and LET definitions with parameters: each call is   *)
(* its body with the arguments put in, as TLA+ defines it.                     *)
EXTENDS Naturals
VARIABLES n, picked
ChooseOne(S, P(_)) == CHOOSE x \in S : P(x) /\ \A y \in S : P(y) => y = x
IsThree(k) == k = 3
Init == n = 0 /\ picked = 0
Next == n < 4 /\ n' = n + 1 /\ picked' = ChooseOne(0..n, LAMBDA x : x = n)
Picked == picked = IF n = 0 THEN 0 ELSE n - 1
Three == ChooseOne(0..9, IsThree) = 3
Twice == LET dbl(k) == k + k IN dbl(n) = 2 * n
Bad == LET under(k) == k < 3 IN under(n)
================================================================================
