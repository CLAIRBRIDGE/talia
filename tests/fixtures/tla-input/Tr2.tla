---------------------------------- MODULE Tr2 ----------------------------------
(* Rule TR2: no annotation. ProcSet, the PlusCal                               *)
(* process set, holds model values and integers. The import reads it as a set  *)
(* of a generated sum by kind, ProcSet = ProcSetProcs(Procs) | ProcSetInt(Int), *)
(* writes each key of pc in its constructor (pc[self], pc[0]), and prints the  *)
(* type it chose. Two and Lit read keys that the domain proof puts in DOMAIN   *)
(* pc: a key bound in a part of the union, and a literal listed in a part.     *)
EXTENDS Naturals
CONSTANT Procs
VARIABLES pc, n
ProcSet == Procs \cup {0} \cup {7}
Init == /\ pc = [self \in ProcSet |-> CASE self \in Procs -> "a"
                                       [] self = 0 -> "m"
                                       [] self = 7 -> "w"]
        /\ n = 0
Step(self) == /\ pc[self] = "a"
              /\ pc' = [pc EXCEPT ![self] = "b"]
              /\ n' = n + 1
Main == /\ pc[0] = "m"
        /\ \A p \in Procs : pc[p] = "b"
        /\ pc' = [pc EXCEPT ![0] = "done"]
        /\ UNCHANGED n
Rest == /\ pc[0] = "done"
        /\ UNCHANGED <<pc, n>>
Next == Main \/ Rest \/ \E self \in Procs : Step(self)
Spec == Init /\ [][Next]_<<pc, n>>
Count == n <= 2
Two == \A p, q \in Procs : pc[p] # "x" /\ pc[q] # "y"
Lit == \A p, q \in Procs : pc[0] # "x" /\ pc[7] = "w"
Keys == DOMAIN pc = ProcSet
NotDone == pc[0] # "done"
\* pc[1]: 1 is not a key of pc. TLC stops at the first state; under two bound
\* names the import refuses the read (rule e).
Bad == \A p, q \in Procs : pc[1] # "x"
================================================================================
