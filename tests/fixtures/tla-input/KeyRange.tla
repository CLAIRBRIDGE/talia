------------------------------ MODULE KeyRange ------------------------------
\* Key rule (j):
\* an integer constant key in a range of integer constants. TLC visits "zeta"
\* first, where each \A is FALSE; native visits "alpha" first and reads the
\* key. Low and LowExpr: the key is in the DOMAIN (imported, judged). Above,
\* Below, ByVar, EndComputed, Minus: it is not, or the rule cannot read it:
\* refused at the \A (a mutant of the rule imports each, and native stops).
EXTENDS Naturals, FiniteSets
CONSTANT N
VARIABLE n
Init == n = 2
Next == n' = (n + 1) % 3
F == [i \in 0 .. N - 1 |-> 0]
G == [i \in 1 .. N |-> 0]
H == [i \in 1 .. Cardinality({7}) |-> 0]
K == [i \in (0 .. N) \ {0} |-> 0]
U == [i \in {7} \cup (0 .. N - 1) |-> 0]
Low == \A s \in {"zeta", "alpha"} : s # "zeta" /\ F[0] = 0
LowExpr == \A s \in {"zeta", "alpha"} : s # "zeta" /\ F[N - 1] = 0 /\ U[1] = 0
Above == \A s \in {"zeta", "alpha"} : s # "zeta" /\ F[N] = 0
Below == \A s \in {"zeta", "alpha"} : s # "zeta" /\ G[0] = 0
ByVar == \A s \in {"zeta", "alpha"} : s # "zeta" /\ F[n] = 0
EndComputed == \A s \in {"zeta", "alpha"} : s # "zeta" /\ H[2] = 0
Minus == \A s \in {"zeta", "alpha"} : s # "zeta" /\ K[0] = 0
=============================================================================
