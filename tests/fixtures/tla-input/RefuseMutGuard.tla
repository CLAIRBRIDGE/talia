---- MODULE RefuseMutGuard ----
\* A condition read while a primed variable has no value, with a part after the
\* first that can stop (rule f; the mutation test of the importer's proof rules).
\* TLC's next-state search tries each part there and stops at the CASE; native
\* stops at the first part that holds and holds with 2 states. Refused at the \/
\* or the \E.
\* NextBetween: x' is set, y' is not.
\* NextExists: a \E whose second element reaches the CASE.
\* NextNamed: the \/ is the body of a definition.
EXTENDS Naturals
VARIABLES x, y
Named == x < 5 \/ (CASE x # x -> TRUE)
Init == x = 0 /\ y = 0
NextBetween == x' = 1 - x /\ (x < 5 \/ (CASE x # x -> TRUE)) /\ y' = y
NextExists == /\ \E i \in 1..2 : IF i = 1 THEN TRUE ELSE (CASE i # i -> TRUE)
              /\ x' = 1 - x
              /\ y' = y
NextNamed == Named /\ x' = 1 - x /\ y' = y
Small == x < 2
====
