---- MODULE CsvArgStop ----
\* The arguments of a dropped call are still evaluated: [i \in 1..2 |-> 10 * i][3] stops
\* TLC and Talia.
EXTENDS Naturals, CSV
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ CSVWrite("%1$s", <<[i \in 1..2 |-> 10 * i][x + 1]>>, "CsvArgStop.csv")
Small == x <= 3
====
