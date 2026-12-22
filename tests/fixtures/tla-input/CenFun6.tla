---- MODULE CenFun6 ----
\* Census FUN6: a function of two arguments.
EXTENDS Naturals
VARIABLE x
Sum == [a \in 0..2, c \in 0..2 |-> (a + c) % 3]
Init == x = 0
Next == x' = Sum[x, 1]
Inv == Sum[x, 0] = x
====
