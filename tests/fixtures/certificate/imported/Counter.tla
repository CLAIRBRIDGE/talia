---- MODULE Counter ----
\* The certificate of a counterexample: the report of
\* `talia check Counter.tla --json` has the field tla_names, and the Lean check places each of
\* its traces out of coverage (class import).
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Small == x < 3
====
