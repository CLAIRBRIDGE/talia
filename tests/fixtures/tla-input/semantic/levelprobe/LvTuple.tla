---- MODULE LvTuple ----
VARIABLE x
T == \E <<a, b>> \in {<<1, 2>>} : a = b
U == \A <<a, b>> \in {<<1, 2>>} : x' = a
W == {<<a, b>> \in {<<1, 2>>} : a = b}
====
