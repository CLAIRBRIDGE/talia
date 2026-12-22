\* modscope C8, emit/prop_admit.rs: a fairness value of an instanced module reads Sequences' Head and
\* Tail of the empty sequence; the root defines its own Head and Tail: refused (totality not proved).
---- MODULE ScopePropHead ----
EXTENDS Naturals
VARIABLE x
Head(s) == 0
Tail(s) == s
Init == x = 0
Next == x' = 1 - x
Abs == INSTANCE ScopePropHeadAbs WITH a <- 0, b <- 0
Plain == Init /\ [][Next]_x
P == Abs!P
====
