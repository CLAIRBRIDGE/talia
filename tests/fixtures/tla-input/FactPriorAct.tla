----------------------------- MODULE FactPriorAct -----------------------------
\* Key rule (l): a fact is read
\* only in a state formula of the emitter, and never across a prime. In each
\* action f2' has the DOMAIN {1}, and the primed \A reads f2'[2]. TLC visits
\* "zeta" first, where the \A is FALSE (x' = 0); native visits "alpha" first.
\* Both refused at the \A (a mutant that reads the unprimed fact for f2' imports).
EXTENDS Naturals
VARIABLES n, f2, x
Init == n = 0 /\ f2 = [i \in {1, 2} |-> 0] /\ x = 0
NextMode == /\ n' = (n + 1) % 3
            /\ f2' = [i \in {1} |-> 0]
            /\ x' = IF f2 \in [{1, 2} -> {0}] /\ (\A s \in {"zeta", "alpha"} : s # "zeta" /\ f2[2] = 0)' THEN 1 ELSE 0
NextPrime == /\ n' = (n + 1) % 3
             /\ f2' = [i \in {1} |-> 0]
             /\ x' = IF \A t \in {"zeta", "alpha"} : f2 \in [{1, 2} -> {0}] /\ (t # "zeta" /\ f2[2] = 0)' THEN 1 ELSE 0
Inv == x \in {0, 1}
=============================================================================
