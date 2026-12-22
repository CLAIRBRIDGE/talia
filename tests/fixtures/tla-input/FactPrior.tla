------------------------------ MODULE FactPrior ------------------------------
\* Key rule (l):
\* a fact v \in S of a conjunct read before the place (also in the body of a
\* definition that the conjunct names: Typed) gives v the shape of an element
\* of S. f2 has the DOMAIN {1, 2}, f1 the DOMAIN {1}; their writes give no
\* shape. TLC visits "zeta" first, where each \A is FALSE; native visits
\* "alpha" first. Ok, OkMsg: imported, judged. Later, Or, Union: no fact gives
\* the read: refused at the \A (a mutant of the rule imports each).
EXTENDS Naturals
VARIABLES n, f1, f2, msgs
Init == /\ n = 0
        /\ f1 \in {[i \in {1} |-> 0]}
        /\ f2 \in {[i \in {1, 2} |-> 0]}
        /\ msgs \in {{[sndr |-> 1], [sndr |-> 3]}}
Next == n' = (n + 1) % 3 /\ UNCHANGED <<f1, f2, msgs>>
H3 == [i \in {1, 3} |-> 0]
Typed == f2 \in [{1, 2} -> {0}] /\ msgs \in SUBSET ([sndr : {1, 2}] \cup [sndr : {1, 2, 3}])
Ok == Typed /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ f2[2] = 0
OkMsg == msgs \in SUBSET [sndr : {1, 3}] /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A m \in msgs : H3[m.sndr] = 0
Later == (\A s \in {"zeta", "alpha"} : s # "zeta" /\ f1[2] = 0) /\ f1 \in [{1, 2} -> {0}]
Or == (f1 \in [{1, 2} -> {0}] \/ n >= 0) /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ f1[2] = 0
Union == Typed /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A m \in msgs : f2[m.sndr] = 0
=============================================================================
