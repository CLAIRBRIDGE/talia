---- MODULE MvoStrQuant ----
\* An \A whose body can stop over S, with Tag = "b" written before S = {a, b}
\* (MvoStrQuant.cfg): TLC 1.7.4 visits b first, where m # B is FALSE, and Visit
\* is violated. Talia's order of the enum is a, b, so the import refuses the \A
\* (before the repair it was admitted and native stopped at the CASE with no
\* arm). MvoStrQuantOk.cfg writes S first and sets B to a: Visit violated on both.
EXTENDS Naturals
CONSTANTS Tag, S, B
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Visit == x >= 0 /\ Tag = Tag /\ \A m \in S : m # B /\ (CASE m = B -> TRUE)
====
