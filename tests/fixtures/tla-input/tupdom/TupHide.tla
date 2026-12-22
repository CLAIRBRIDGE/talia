------------------------------ MODULE TupHide ------------------------------
(* The root defines a tuple T; the T of TupL's AllSmall is its parameter, not *)
(* the root's T.                                                              *)
EXTENDS Naturals
VARIABLE x
I == INSTANCE TupL
T == <<1, 2>>
Init == x = 0
Next == x' = x
Inv == I!AllSmall(<<5, 6, 7>>)
=============================================================================
