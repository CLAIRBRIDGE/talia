---- MODULE JudgePaths ----
EXTENDS Naturals, TLC
CONSTANT Proc
VARIABLES owner, count
Init == owner \in Proc /\ count = 0
Next == count < 1 /\ owner' \in Proc /\ count' = count + 1
TypeOK == owner \in Proc /\ count \in 0..1
Live == <>(count = 1)
Sym == Permutations(Proc)
====
