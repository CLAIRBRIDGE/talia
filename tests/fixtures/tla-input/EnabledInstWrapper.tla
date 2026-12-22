---- MODULE EnabledInstWrapper ----
VARIABLE x
Inner == INSTANCE EnabledInstAbs WITH a <- x, b <- x
Inv == Inner!Inv
====
