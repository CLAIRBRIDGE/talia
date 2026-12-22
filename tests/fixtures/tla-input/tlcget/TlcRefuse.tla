---- MODULE TlcRefuse ----
\* Each cfg TlcRefuse*.cfg reaches one form that the import refuses: a value of
\* TLC's run, a register that is read, a command to TLC, or a call that writes a
\* file in a place where its value decides the result.
EXTENDS Naturals, TLC, CSV, Json
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
ConfigInv == TLCGet("config").mode = "bfs"
LevelInv == TLCGet("level") < 10
RegNext == x < 3 /\ x' = x + 1 /\ TLCSet(1, x)
RegInv == TLCGet(1) >= 0
DiameterInv == TLCGet("diameter") > 0
AllInv == TLCGet("all") = <<>>
ExitNext == x < 3 /\ x' = x + 1 /\ TLCSet("exit", x = 2)
ExitInv == x < 5 \/ TLCSet("exit", TRUE)
PauseNext == x < 3 /\ x' = x + 1 /\ TLCSet("pause", TRUE)
VarKeyNext == x < 3 /\ x' = x + 1 /\ TLCSet(x, 1)
CsvInv == x < 5 \/ CSVWrite("%1$s", <<x>>, "inv.csv")
JsonProp == [](x < 5 \/ JsonSerialize("prop.json", <<x>>))
CsvInit == x = 0 /\ CSVWrite("%1$s", <<x>>, "init.csv")
CsvGuardNext == IF CSVWrite("%1$s", <<x>>, "g.csv") THEN x' = (x + 1) % 3 ELSE x' = 0
CsvAltNext == CSVWrite("%1$s", <<x>>, "alt.csv") \/ (x < 3 /\ x' = x + 1)
CsvForallNext == x < 3 /\ x' = x + 1 /\ \A i \in 1..2 : CSVWrite("%1$s", <<i>>, "all.csv")
PrintAltInv == x < 5 \/ PrintT(<<"bad", x>>)
ReadInit == x = CSVRecords("in.csv")
SetCsvInv == TLCSet(1, CSVWrite("%1$s", <<x>>, "set.csv")) /\ x < 5
Report(v) == PrintT(v)
PrintDefInv == x < 5 \/ Report(x)
PrintLetInv == LET R == PrintT(x) IN x < 5 \/ R
====
