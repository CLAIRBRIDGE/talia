-------------------------------- MODULE OpParam --------------------------------
(* Operator parameters of an instanced module: F <- an operator name, G <- a *)
(* LAMBDA, and F left out (it stands for the F of this module).              *)
EXTENDS Naturals
VARIABLE x
Double(n) == 2 * n
F(n) == n + 1
I == INSTANCE OpParamBase WITH F <- Double, G <- LAMBDA a, b : a + b
J == INSTANCE OpParamBase WITH G <- LAMBDA a, b : a * b
Init == x = 0
Next == x' = (x + 1) % 5
Small == I!Twice(x) < 20
Plus == I!Sum(x) = 2 * x + 1
Shift == J!Twice(x) = x + 2 /\ J!Sum(x) = x * (x + 1)
Big == I!Twice(x) < 12
================================================================================
