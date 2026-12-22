Notes before the module header, which SANY ignores: `backquotes`, $ and ```.

-------------------------------- MODULE MultiMod -------------------------------
(* Text before the header and after the end line, and a subscript through   *)
(* an instance in a property: [][A]_H!vars, as EWD998PCal writes it.        *)
EXTENDS Naturals
VARIABLE n
Limit == 3
H == INSTANCE MultiModCounter
Init == n = 0
Next == H!Inc
Spec == Init /\ [][Next]_n
Refines == [][H!Inc]_H!vars
Inv == n <= Limit
Big == n < Limit
================================================================================
Notes after the end line, which SANY ignores: `backquotes` and $.
