---- MODULE ScopeTlcGetLib ----
EXTENDS TLC, Naturals
Depth == TLCGet("level") >= 0
====
