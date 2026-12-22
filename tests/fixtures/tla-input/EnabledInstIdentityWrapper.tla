---- MODULE EnabledInstIdentityWrapper ----
VARIABLES a, b
Inner == INSTANCE EnabledInstAbs WITH a <- a, b <- b
Inv == Inner!Inv
====
