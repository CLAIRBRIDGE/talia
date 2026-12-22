------------------------------- MODULE InstNest --------------------------------
(* An INSTANCE inside an instanced module: M!L!LNext reaches InstLeaf through  *)
(* two substitutions (c <- n, then n <- k).                                    *)
EXTENDS Naturals
VARIABLE k
M == INSTANCE InstMid WITH Max <- 3, n <- k
Init == M!MInit
Next == M!MNext
Inv == M!Low
Small == k < 3
================================================================================
