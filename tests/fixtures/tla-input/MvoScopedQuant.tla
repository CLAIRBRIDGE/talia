---- MODULE MvoScopedQuant ----
\* An \A whose body can stop (rule e) over S, with
\* None = [MvoScopedM]b written before S = {a, b} (MvoScopedQuant.cfg): TLC 1.7.4
\* visits b first, where m # I!None is FALSE, and Visit is violated. Talia's
\* order of the enum is a, b, so the import refuses the \A (before the repair it
\* was admitted and native stopped at the CASE with no arm). MvoScopedQuantOk.cfg
\* names a first: both visit a first, and Visit is violated on both.
EXTENDS Naturals
CONSTANT S
VARIABLE x
I == INSTANCE MvoScopedM
Init == x = 0
Next == x' = 1 - x
Visit == x >= 0 /\ \A m \in S : m # I!None /\ (CASE m = I!None -> TRUE)
====
