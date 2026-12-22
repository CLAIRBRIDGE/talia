---- MODULE RefuseMutKeys ----
\* Places where TLC stops that the proofs of rule g must not call safe (the
\* mutation test of the importer's proof rules). In each invariant TLC visits
\* "zeta" first, where the \A is FALSE; native visits "alpha" first and reaches
\* the stop. Each is refused at the outer \A. One cfg per invariant.
\* Falses: the false parts of an IF guard do not hold after the IF.
\* Macro: an argument of P that can stop, read inside P's \A.
\* Index: 1..Len(S) is not the domain of T.
\* DivConst: the divisor D is a cfg constant 0.
\* TailEmpty: Tail of the empty sequence.
\* PickEmpty: CHOOSE over 1..0 with the condition TRUE has no witness.
\* NotEmptyOther: T # {} says nothing of S.
\* SameOther: \E i \in 1..2 : TRUE is no witness for a CHOOSE over 1..0.
\* KeyAll: Op38(b) with b \in 1..3; another call passes 1..2.
\* EnumSome: a member of M is not in Sub.
\* KeyUnknown: the call Op41(x + 2) computes its argument.
\* TwoDomains: Get reads g[k]; one call passes G2 (DOMAIN 1..1), a later one G1 (1..2).
\* SameValue: the cfg value of Wide is not that of Narrow (only a superset).
\* UnionPart: one part of the union 1..2 \cup 3..4 is within 1..2, not both.
\* EqualEnd: z = 3 false removes 3 from 1..3, not 1: z = 1 reads F23[1].
EXTENDS Integers, Sequences
CONSTANTS D, M, Sub, Wide, Narrow
VARIABLES x, q
Init == x = 0 /\ q = Tail(<<1>>)
Next == x' = 1 - x /\ q' = q
F2x == [i \in 1..2 |-> 0]
F23 == [i \in 2..3 |-> 0]
S == <<1, 2, 3>>
T == <<1>>
Empty == 1..0
Two == 1..2
FSub == [i \in Sub |-> 0]
FNarrow == [i \in Narrow |-> 0]
Op38(p) == F2x[p] = 0
Many == \A a \in 1..2 : Op38(a)
Op41(p) == F2x[p] = 0
Some41 == \A a \in 1..2 : Op41(a)
G1[i \in 1..2] == 0
G2[i \in 1..1] == 0
Get(g, U) == \A k \in U : g[k] = 0
P(v) == \A s \in {"zeta", "alpha"} : s # "zeta" /\ v
Falses == x >= 0 /\ \A s \in {"zeta", "alpha"} :
            s # "zeta" /\ \A k \in 1..3 : (IF k > 2 \/ k < 1 THEN TRUE ELSE TRUE) /\ F2x[k] = 0
Macro == x >= 0 /\ P(CASE x = 5 -> TRUE)
Index == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A i \in 1..Len(S) : T[i] = 1
DivConst == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ 1 % D = 0
TailEmpty == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ Len(Tail(q)) = 0
PickEmpty == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ (CHOOSE i \in 1..0 : TRUE) = 1
NotEmptyOther == x >= 0 /\ \A s \in {"zeta", "alpha"} :
                   s # "zeta" /\ (IF Two # {} THEN (CHOOSE i \in Empty : TRUE) = 1 ELSE TRUE)
SameOther == x >= 0 /\ \A s \in {"zeta", "alpha"} :
               s # "zeta" /\ (\E i \in 1..2 : TRUE) /\ (CHOOSE i \in 1..0 : TRUE) = 1
KeyAll == x >= 0 /\ Many /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A b \in 1..3 : Op38(b)
EnumSome == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A m \in M : FSub[m] = 0
KeyUnknown == x >= 0 /\ Some41 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ Op41(x + 2)
TwoDomains == x >= 0 /\ (\A s \in {"zeta", "alpha"} : s # "zeta" /\ Get(G2, 1..2)) /\ Get(G1, 1..2)
SameValue == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A k \in Wide : FNarrow[k] = 0
UnionPart == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ \A k \in 1..2 \cup 3..4 : F2x[k] = 0
EqualEnd == x >= 0 /\ \A s \in {"zeta", "alpha"} :
              s # "zeta" /\ \A z \in 1..3 : IF z = 3 \/ F23[z] = 0 THEN TRUE ELSE TRUE
====
