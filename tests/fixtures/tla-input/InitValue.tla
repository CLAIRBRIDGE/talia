---- MODULE InitValue ----
\* Init: once every variable has a value, TLC reads the later conjuncts as values,
\* left to right (Value: the CASE is never computed). While a variable has no value,
\* TLC tries every disjunct (Branch: TLC and native both stop at the CASE).
EXTENDS Naturals
VARIABLES x, y
Value == x = 0 /\ y = 0 /\ (x < 5 \/ (CASE 1 # 1 -> TRUE))
Branch == x = 0 /\ (x < 5 \/ (CASE 1 # 1 -> TRUE)) /\ y = 0
Next == UNCHANGED <<x, y>>
Small == x < 2
====
