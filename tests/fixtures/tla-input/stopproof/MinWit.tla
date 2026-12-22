---- MODULE MinWit ----
(* Min witness rule: Min(S) over the non-empty constant set S has a witness        *)
(* (its least element), so the CHOOSE conditions below cannot stop.       *)
EXTENDS Integers
S == {3, 1, 2}
Min(T) == CHOOSE v \in T : \A w \in T : v <= w
Max(T) == CHOOSE v \in T : \A w \in T : w <= v
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Ok == (CHOOSE s \in {1, 2} : x + Min(S) >= s) >= 1
Top == (CHOOSE s \in {1, 3} : Max(S) <= s + x) = 3
====
