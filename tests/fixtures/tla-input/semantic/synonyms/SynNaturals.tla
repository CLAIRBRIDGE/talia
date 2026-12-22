---- MODULE SynNaturals ----
EXTENDS Naturals, Sequences
Use == /\ (1 \leq 2) /\ (1 =< 2) /\ (1 <= 2) /\ (2 \geq 1) /\ (2 >= 1)
       /\ (<<1>> \o <<2>>) = (<<1>> \circ <<2>>)
====
