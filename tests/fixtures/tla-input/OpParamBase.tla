------------------------------ MODULE OpParamBase ------------------------------
(* A module with operator parameters, instanced by OpParam.                  *)
EXTENDS Naturals
CONSTANT F(_), G(_, _)
Twice(n) == F(F(n))
Sum(n) == G(n, n + 1)
================================================================================
