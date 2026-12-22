-------------------------------- MODULE ArgStop -------------------------------
(* An operator argument that holds a place where TLC stops (a CASE without     *)
(* OTHER), passed to an operator that reads it only when c holds. TLC does not *)
(* evaluate the argument where the body does not read it (n = 0): Ok and Ok2   *)
(* hold. The import must not evaluate it there either.                          *)
EXTENDS Naturals
VARIABLE n
Pick(c, v) == IF c THEN v ELSE 0
Label(k) == CASE k = 1 -> 10 [] k = 2 -> 20
Init == n = 0
Next == n' = (n + 1) % 3
Ok == Pick(n > 0, Label(n)) >= 0
Ok2 == Pick(n > 0, CASE n = 1 -> 1 [] n = 2 -> 2) >= 0
================================================================================
