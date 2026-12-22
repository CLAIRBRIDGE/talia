---- MODULE AssumeCsvAssume ----
\* Refused: this ASSUME.
EXTENDS Naturals, TLC, CSV
VARIABLE x
ASSUME CSVWrite("%1$s", <<1>>, "assume.csv")
Init == x = 0
Next == x' = (x + 1) % 3
====
