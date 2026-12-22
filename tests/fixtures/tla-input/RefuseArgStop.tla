----------------------------- MODULE RefuseArgStop ----------------------------
(* The argument v of the recursive Sum holds a CASE without OTHER; Sum reads v *)
(* only when k > 0. Talia evaluates the argument at the call: refused.        *)
EXTENDS Naturals
VARIABLE n
RECURSIVE Sum(_, _)
\* @talia: decreases k
Sum(k, v) == IF k = 0 THEN 0 ELSE v + Sum(k - 1, v)
Init == n = 0
Next == n' = (n + 1) % 3
Ok == Sum(n, CASE n = 1 -> 1 [] n = 2 -> 2) >= 0
================================================================================
