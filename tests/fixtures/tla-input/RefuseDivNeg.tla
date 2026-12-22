---- MODULE RefuseDivNeg ----
\* SANY reports a precedence conflict between \div and the prefix - here.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) \div -2
====
