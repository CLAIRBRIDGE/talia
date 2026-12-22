---- MODULE RefuseMutTyped ----
\* Rule TR2 makes no sum of typed model values (the mutation test of the
\* importer's proof rules): TLC stops when it compares the typed model value
\* p_one with 0 while it builds pc. The first try's refusal stands.
EXTENDS Naturals
CONSTANT Procs
VARIABLE pc
ProcSet == Procs \cup {0}
Init == pc = [self \in ProcSet |-> "a"]
Next == UNCHANGED pc
Inv == pc[0] = "a"
====
