---- MODULE RefuseTlcGet ----
\* Census TLC4: TLCGet. The import refuses it (a refusal test).
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == TLCGet("level") >= 0
====
