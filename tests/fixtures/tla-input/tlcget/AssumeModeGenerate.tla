---- MODULE AssumeModeGenerate ----
\* Refused: this ASSUME.
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME TLCGet("config").mode = "generate"
Init == x = 0
Next == x' = (x + 1) % 3
====
