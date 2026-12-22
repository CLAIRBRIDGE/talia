---- MODULE CenCon1 ----
\* Census CON1, CFG3: CONSTANTs bound to an integer, a Boolean and a string.
EXTENDS Naturals
CONSTANT N, B, Word
VARIABLE x
Init == x = 0
Next == x' = IF B THEN (x + 1) % N ELSE x
Inv == x < N /\ Word = "go"
====
