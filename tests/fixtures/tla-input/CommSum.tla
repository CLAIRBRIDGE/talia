-------------------------------- MODULE CommSum --------------------------------
(* Rows of the community table: Functions                                     *)
(* FoldFunctionOnSet and FoldFunction with +, SumFunctionOnSet, SumFunction,  *)
(* Range on a function.                                                       *)
(* EWD998 writes Sum(f, S) == FoldFunctionOnSet(+, 0, f, S).                  *)
EXTENDS Naturals, Integers, Functions
CONSTANT N
VARIABLE c
Node == 0..N - 1
Init == c = [n \in Node |-> 0]
Next == \E n \in Node : c[n] < 2 /\ c' = [c EXCEPT ![n] = @ + 1]
Sum(f, S) == FoldFunctionOnSet(+, 0, f, S)
Inv == /\ Sum(c, Node) = SumFunction(c)
       /\ SumFunctionOnSet(c, {}) = 0
       /\ FoldFunction(+, 5, c) = 5 + SumFunction(c)
       /\ \A n \in Node : Sum(c, {n}) = c[n]
       /\ FoldFunctionOnSet(+, -1, c, Node \ {0}) = Sum(c, Node) - c[0] - 1
Bounded == SumFunction(c) <= 2 * N /\ Range(c) \subseteq 0..2 /\ 0 \in Range([n \in Node |-> 0])
Small == SumFunction(c) < 3
(* A key outside DOMAIN c: TLC stops with an error, and so does the import.   *)
Outside == Sum(c, Node \cup {N}) >= 0
================================================================================
