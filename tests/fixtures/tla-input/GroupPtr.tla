------------------------------- MODULE GroupPtr -------------------------------
\* Fairness on P(1) \/ P(2), where Next takes only P(1). P(i) calls A(f[i]),
\* and f[1] # f[2]: the step A(f[2]) adds 2 to x, which Next never does. TLC
\* sees x in 0..4 (5 states) and Inv holds. A group of the step for the fair
\* formula would add the steps of P(2): x = 3 -> 5, Inv violated (measured on
\* the main line, where f[i] under i = 2 matched f[i] under i = 1 as the same
\* node). Refused. Q(i) calls A(f[1]), which reads no parameter: Q(2) is the
\* action Q(1), so SpecSame is a group of the step, equal to TLC.
EXTENDS Naturals
VARIABLES f, x
vars == <<f, x>>
Init == f = [i \in 1..2 |-> i] /\ x = 0
A(v) == x < 4 /\ x' = x + v /\ f' = f
P(i) == A(f[i])
Next == P(1) \/ UNCHANGED vars
Spec == Init /\ [][Next]_vars /\ WF_vars(P(1) \/ P(2))
Q(i) == A(f[1])
NextSame == Q(1) \/ UNCHANGED vars
SpecSame == Init /\ [][NextSame]_vars /\ WF_vars(Q(1) \/ Q(2))
Inv == x <= 4
Live == <>(x = 4)
=============================================================================
