---- MODULE AssumeWorkerFour ----
\* Refused: this ASSUME.
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME TLCGet("config").worker = 4
Init == x = 0
Next == x' = (x + 1) % 3
====
