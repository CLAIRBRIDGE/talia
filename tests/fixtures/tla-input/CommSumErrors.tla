----------------------------- MODULE CommSumErrors -----------------------------
EXTENDS Integers, Functions
VARIABLE n
Init == n = 0
Next == UNCHANGED n
Huge == [i \in {0, 1, 2} |-> (2147483647 ^ 2) + n]
SumOverflow == SumFunction(Huge) = 0
SumOnOverflow == SumFunctionOnSet(Huge, {0, 1, 2}) = 0
FoldOverflow == FoldFunction(+, 1, Huge) = 0
FoldOnOverflow == FoldFunctionOnSet(+, 1, Huge, {0, 1, 2}) = 0
Missing == SumFunctionOnSet([i \in {0} |-> n], {1}) = 0
================================================================================
