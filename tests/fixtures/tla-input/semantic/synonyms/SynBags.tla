---- MODULE SynBags ----
EXTENDS Bags
Inv == EmptyBag \oplus EmptyBag = EmptyBag
Inv2 == EmptyBag (-) EmptyBag = EmptyBag
====
