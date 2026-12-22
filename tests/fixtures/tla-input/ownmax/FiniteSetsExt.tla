---- MODULE FiniteSetsExt ----
EXTENDS Naturals
\* A changed definition, on purpose: this Max gives the SMALLEST member.
Max(S) == CHOOSE m \in S : \A n \in S : m <= n
====
