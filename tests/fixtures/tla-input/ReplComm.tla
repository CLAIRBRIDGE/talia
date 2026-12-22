---- MODULE ReplComm ----
\* Operators of the community table under a cfg substitution: Max itself, and
\* SumFunctionOnSet, which SumFunction reaches. TLC evaluates the targets.
EXTENDS Naturals, FiniteSetsExt, Functions
VARIABLE x
Init == x = 0
Next == x' = 1 - x
MyMax(S) == 0
MySumOn(f, S) == 7
InvMax == x >= 0 /\ Max({1, 2}) = 2
InvSum == x >= 0 /\ SumFunction([i \in {1, 2} |-> i]) = 3
====
