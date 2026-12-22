---- MODULE CenSet6 ----
\* Census SET6, Q1 (a tuple binder in a quantifier): S \X T and a tuple binder in \E.
EXTENDS Naturals
VARIABLE p
Init == p = <<0, 0>>
Next == \E <<a, c>> \in {0, 1} \X {0, 1} : a # p[1] /\ p' = <<a, c>>
Inv == p \in {0, 1} \X {0, 1}
====
