---- MODULE RefuseMutOrder ----
\* \A over values whose order in TLC is not their order in Talia, with a body
\* that can stop (rule e; the mutation test of the importer's proof rules). TLC
\* visits the first element in its order, where the \A is FALSE; native visits
\* another first and reaches the CASE. Refused at the \A.
\* Sets: TLC orders sets of sets by size first ({3} before {1, 2}).
\* Enum: the cfg names b (C = b) before a, so TLC's order of A is b, a; the
\* enum's members are a, b (the order of A = {a, b}).
EXTENDS Naturals
CONSTANTS C, A
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Sets == x >= 0 /\ \A t \in {{3}, {1, 2}} : t # {3} /\ (CASE t = {3} -> TRUE)
Enum == x >= 0 /\ \A m \in A : m # C /\ (CASE m = C -> TRUE)
====
