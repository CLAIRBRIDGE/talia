---- MODULE ChBool ----
\* CHOOSE over Booleans and over integers with a
\* negative one; TLC orders them by value: FALSE first, then -1.
EXTENDS Integers
VARIABLES b, i
Init == /\ b = CHOOSE x \in BOOLEAN : TRUE
        /\ i = CHOOSE k \in {2, -1, 0} : TRUE
Next == UNCHANGED <<b, i>>
Picked == b = FALSE /\ i = -1
====
