---- MODULE MinStrict ----
(* Min witness rule, neighbours: `<` has no witness (TLC stops: no element is less  *)
(* than itself); the empty set has none.                                  *)
EXTENDS Integers
S == {3, 1, 2}
E == {}
Least(T) == CHOOSE v \in T : \A w \in T : v < w
Min(T) == CHOOSE v \in T : \A w \in T : v <= w
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Strict == (CHOOSE s \in {1, 2} : x + Least(S) >= s) >= 1
Empty == (CHOOSE s \in {1, 2} : x + Min(E) >= s) >= 1
====
