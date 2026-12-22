---- MODULE SubstCsv ----
\* CSVWrite through a cfg substitution W <- CSVWrite, beside a definition named
\* PrintT: refused at the substitution (merge re-read R1; before: a panic).
EXTENDS Naturals, CSV
CONSTANT W(_, _, _)
VARIABLE x
PrintT(v) == v
Init == x = 0
Next == x' = (x + 1) % 3 /\ W("%1$s", <<x>>, "w.csv")
====
