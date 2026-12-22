---- MODULE RefuseTr2Mixed ----
\* ProcSet holds an integer and a string: TLC stops when it compares them (it
\* cannot build pc). Rule TR2 makes no sum of integers and strings: refused.
EXTENDS Naturals
CONSTANT Procs
VARIABLE pc
ProcSet == Procs \cup {0} \cup {"main"}
Init == pc = [self \in ProcSet |-> "a"]
Next == UNCHANGED pc
====
