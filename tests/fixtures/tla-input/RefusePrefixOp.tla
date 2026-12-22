---- MODULE RefusePrefixOp ----
\* Census OP11 (a user prefix operator): a user prefix operator symbol. The import refuses it (a refusal test).
EXTENDS Naturals
VARIABLE x
-. a == 0 - a
Init == x = 0
Next == x' = 1 - x
Inv == -. x <= 0
====
