---- MODULE RefuseQuantMany ----
\* TLC varies i fastest: <<1, 1>>, <<2, 1>> decides; native visits <<1, 2>> second
\* and reaches the CASE: refused.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x >= 0 /\ \E i, j \in 1..2 :
         IF i = 1 /\ j = 1 THEN FALSE
         ELSE IF i = 2 /\ j = 1 THEN TRUE ELSE (CASE i # i -> TRUE)
====
