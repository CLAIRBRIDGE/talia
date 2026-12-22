------------------------------- MODULE GuardKey -------------------------------
(* Key rules (h) and (i) of the domain proof, as in                            *)
(* GameOfLife: sc reads grid[<<x, y>>] in the last part of a \/ guard; the      *)
(* earlier parts are false there, so x and y are in 1..N, and Pos is the set   *)
(* map {<<x, y>> : x, y \in 1..N}. sc is an argument of the recursive Sum.     *)
EXTENDS Integers
CONSTANT N
VARIABLE grid
RECURSIVE Sum(_, _)
Sum(f, S) == IF S = {} THEN 0
                       ELSE LET k == CHOOSE k \in S : TRUE
                            IN  f[k] + Sum(f, S \ {k})
Pos == {<<x, y>> : x, y \in 1..N}
Ring == (0 .. N + 1) \X (0 .. N + 1)
sc[<<x, y>> \in (0 .. N + 1) \X (0 .. N + 1)] ==
    CASE \/ x = 0 \/ y = 0
         \/ x > N \/ y > N
         \/ ~grid[<<x, y>>] -> 0
      [] OTHER -> 1
\* Without x > N: sc2[<<N + 1, 1>>] reads grid outside Pos; TLC stops.
sc2[<<x, y>> \in (0 .. N + 1) \X (0 .. N + 1)] ==
    CASE \/ x = 0 \/ y = 0
         \/ y > N
         \/ ~grid[<<x, y>>] -> 0
      [] OTHER -> 1
Init == grid \in [Pos -> BOOLEAN]
Next == grid' = [p \in Pos |-> ~grid[p]]
Live == Sum(sc, Ring) <= N * N
Some == Sum(sc, Ring) > 0
Live2 == Sum(sc2, Ring) <= N * N
================================================================================
