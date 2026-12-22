------------------------------ MODULE RefuseShrink ------------------------------
EXTENDS Integers
Half(m) == m \div 2
RECURSIVE Bits(_)
Bits(m) == IF m = 0 THEN 0 ELSE 1 + Bits(Half(m))
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Bits(x) <= 2
================================================================================
