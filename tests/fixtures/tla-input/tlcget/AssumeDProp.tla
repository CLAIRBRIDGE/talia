---- MODULE AssumeDProp ----
\* Refused: this ASSUME.
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME TLCGet("-Dtlc2.tool.impl.Tool.cdot") = "true"
Init == x = 0
Next == x' = (x + 1) % 3
====
