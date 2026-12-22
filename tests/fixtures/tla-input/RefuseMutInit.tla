---- MODULE RefuseMutInit ----
\* A value written in Init that can stop, followed by a named condition that can
\* exclude the state (the Init write rule; the mutation test of the importer's
\* proof rules). TLC computes x first and stops at the CASE; the import as a set
\* tests Big first. Refused at the write.
EXTENDS Naturals
VARIABLES x, y
Big == y > 2
Init == \/ x = 0 /\ y = 0
        \/ x = (CASE 1 # 1 -> 0) /\ y = 0 /\ Big
Next == UNCHANGED <<x, y>>
Small == x < 2
====
