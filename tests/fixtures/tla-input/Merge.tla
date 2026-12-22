-------------------------------- MODULE Merge --------------------------------
(* Two cfg sets of model values meet in one value (Reads \cup Writes): the     *)
(* importer makes their enums one. MergeSym.cfg adds symmetry on one set.      *)
EXTENDS Naturals, Sequences, TLC
CONSTANTS Reads, Writes
VARIABLE log
Commands == Reads \cup Writes
Init == log = <<>>
Next == /\ Len(log) < 2
        /\ \E c \in Commands : log' = Append(log, c)
Typed == \A i \in 1..Len(log) : log[i] \in Commands
NoTwoWrites == Len(log) < 2 \/ \E i \in 1..Len(log) : log[i] \in Reads
Perms == Permutations(Reads)
==============================================================================
