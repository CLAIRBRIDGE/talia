---- MODULE DomProof ----
\* Function reads whose key the import proves in the DOMAIN, in forms where TLC
\* stops early: two bound names, a quantifier over strings, a CHOOSE, a guard read
\* before the writes, a write before a later condition. TLC never stops at them,
\* and neither does the import.
EXTENDS Naturals
CONSTANT N
VARIABLES pc, cnt, net, coord
Procs == 1..N
F == [s \in {"zeta", "alpha"} |-> 1]
Leader == CHOOSE p \in Procs : TRUE
Init == /\ pc = [p \in Procs |-> "a"]
        /\ cnt = [p \in Procs |-> 0]
        /\ net = [p \in Procs |-> [q \in Procs |-> 0]]
        /\ coord = [vote |-> [p \in Procs |-> "w"], done |-> FALSE]
Step(self) == /\ pc[self] = "a" \/ cnt[self] = 1
              /\ cnt' = [cnt EXCEPT ![self] = cnt[self] + 1]
              /\ cnt[self] < 2
              /\ pc' = [pc EXCEPT ![self] = IF pc[self] = "a" THEN "b" ELSE "a"]
              /\ net' = [net EXCEPT ![self][Leader] = @ + 1]
              /\ coord' = [coord EXCEPT !.vote[self] = "y"]
Done == /\ \A p \in Procs : cnt[p] = 2
        /\ ~coord.done
        /\ coord' = [coord EXCEPT !.done = TRUE]
        /\ UNCHANGED <<pc, cnt, net>>
Next == (\E self \in Procs : Step(self)) \/ Done
Two == \A p, q \in Procs : pc[p] = "a" \/ pc[q] # "x" \/ net[p][q] > 9
Str == \E s \in {"zeta", "alpha"} : s = "zeta" \/ F[s] = 1
Pick == (CHOOSE p \in Procs : p = Leader \/ pc[p] = "b") = Leader
Votes == \A p, q \in Procs : coord.vote[p] = "w" \/ coord.vote[q] \in {"w", "y"}
====
