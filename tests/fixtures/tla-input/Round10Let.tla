---- MODULE Round10Let ----
EXTENDS Round10LetE
VARIABLE a
Init == x = 0 /\ a = 0
Next == UNCHANGED <<x, a>>
Inv == Good
====
