---- MODULE AssumeConfigDepth ----
\* Refused: this ASSUME.
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME TLCGet("config").depth = 100
Init == x = 0
Next == x' = (x + 1) % 3
====
