---- MODULE CenFunDef ----
\* Census X:fundef, X:tuple-binder: a function definition f[x \in S] == e and a tuple binder in a set image.
EXTENDS Naturals
VARIABLE x
sq[n \in 0..2] == n * n
Init == x = 0
Next == x' = (x + 1) % 3
Inv == sq[x] <= 4 /\ {a + b : <<a, b>> \in {0, 1} \X {0, 1}} = {0, 1, 2}
====
