---- MODULE RefuseMutOption ----
\* The checked unwrap of an Option is a place where TLC stops (rule e; the
\* mutation test of the importer's proof rules). TLC visits "zeta" first, where
\* the \A is FALSE; native visits "alpha" first and reads NoVal + 1. Refused at
\* the \A.
EXTENDS Naturals
CONSTANT
  \* @talia none
  NoVal
VARIABLES
  \* @talia: Option(Int)
  last
Init == last = NoVal
Next == last' = IF last = NoVal THEN 0 ELSE (last + 1) % 3
Inv == \A s \in {"zeta", "alpha"} : s # "zeta" /\ last + 1 > 0
====
