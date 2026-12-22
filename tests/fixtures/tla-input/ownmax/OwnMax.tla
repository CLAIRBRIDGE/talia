---- MODULE OwnMax ----
(* A module file in the folder of the spec                                    *)
(* always wins and is imported as text. This folder's FiniteSetsExt gives     *)
(* the SMALLEST member as Max; the table must not replace it.                 *)
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
Init == x = 0
Next == x' = Max({1, 2, 3})
Inv == x \in {0, 1}
====
