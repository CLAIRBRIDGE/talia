---- MODULE Round3UnusedFixedFold ----
EXTENDS Integers, Sequences
VARIABLE x
RECURSIVE FoldL(_, _, _)
FoldL(Op(_, _), acc, s) == IF Len(s) = 0 THEN acc ELSE FoldL(Op, Op(acc, Head(s)), Tail(s))
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
