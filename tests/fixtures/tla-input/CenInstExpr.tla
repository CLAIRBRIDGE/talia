---- MODULE CenInstExpr ----
\* Census (v <- expr with an expression that is not a name), INST3: a refinement mapping to an expression.
EXTENDS Naturals
VARIABLE x
I == INSTANCE InstHelp WITH n <- x + 1, Max <- 2
Init == x = 0
Next == x' = (x + 1) % 3
Inv == I!Below
====
