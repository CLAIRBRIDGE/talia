---- MODULE OwnPrintCsv ----
\* A definition named PrintT beside a CSVWrite line: refused (tlc_ops.rs).
EXTENDS Naturals, CSV
VARIABLE x
PrintT(v) == v
Init == x = 0
Next == x' = (x + 1) % 3 /\ CSVWrite("%1$s", <<x>>, "own.csv")
====
