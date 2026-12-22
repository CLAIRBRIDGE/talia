------------------------------ MODULE TupHideExt ------------------------------
(* AllSmall(T) of TupL through EXTENDS; the root defines a tuple T.            *)
EXTENDS TupL
VARIABLE x
T == <<1, 2>>
Init == x = 0
Next == x' = x
Inv == AllSmall(<<5, 6, 7>>)
=============================================================================
