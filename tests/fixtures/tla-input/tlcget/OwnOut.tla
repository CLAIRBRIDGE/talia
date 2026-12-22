---- MODULE OwnOut ----
\* Definitions of the spec named CSVWrite, JsonSerialize and ndJsonSerialize,
\* with no EXTENDS CSV or Json: the user's operators, kept as they are.
EXTENDS Naturals
VARIABLE x
CSVWrite(t, v, f) == f > 0
JsonSerialize(f, v) == v
ndJsonSerialize(f, v) == v
Init == x = 0
Next == x' = (x + 1) % 3 /\ CSVWrite("t", <<x>>, x + 1)
Inv == JsonSerialize("f", x < 2) \/ ndJsonSerialize("g", FALSE)
====
