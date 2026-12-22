---- MODULE LvUserInfix ----
VARIABLE x
a ++ b == a \/ b
Act == (x' = 1) ++ (x' = 2)
Tmp == ([](x = 1)) ++ (<>(x = 2))
====
