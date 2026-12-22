---- MODULE EnabledInstAliasWrapper ----
VARIABLE x
a == x
b == x
Inner == INSTANCE EnabledInstAbs WITH a <- a, b <- b
Inv == Inner!Inv
====
