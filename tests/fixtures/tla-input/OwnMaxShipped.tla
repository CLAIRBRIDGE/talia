---- MODULE OwnMaxShipped ----
(* The control of ownmax/OwnMax.tla: FiniteSetsExt is the shipped text (or    *)
(* the library copy), so Max({1, 2, 3}) is 3 and Inv is violated.            *)
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
Init == x = 0
Next == x' = Max({1, 2, 3})
Inv == x \in {0, 1}
====
