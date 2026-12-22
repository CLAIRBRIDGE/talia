---- MODULE CsvLine ----
\* CSVWrite as a line of an action: TRUE, no state changes; dropped with a
\* warning. The second branch writes under \E over an empty set: never enabled,
\* so x = 3 deadlocks. TLC 1.7.4 cannot load CSV; the pinned 1.8 build judges.
EXTENDS Naturals, CSV
VARIABLE x
Init == x = 0
Next == \/ /\ x < 3
           /\ x' = x + 1
           /\ CSVWrite("%1$s#%2$s", <<x, x'>>, "CsvLine.csv")
        \/ /\ x = 3
           /\ \E i \in 1..0 : /\ x' = 0
                              /\ CSVWrite("%1$s", <<i>>, "CsvLine.csv")
Small == x <= 3
====
