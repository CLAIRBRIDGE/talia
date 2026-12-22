---- MODULE StrengthAbs ----
EXTENDS Naturals
VARIABLE a
Toggle == (a = 0 /\ a' = 1) \/ (a = 1 /\ a' = 0)
Hit == a = 0 /\ a' = 2
Weak == WF_a(Hit)
Strong == SF_a(Hit)
====
