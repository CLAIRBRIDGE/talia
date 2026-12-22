---- MODULE ChD2Seq ----
\* CHOOSE over sequences and over functions of
\* integers. TLC orders sequences by their length first (probe PC, C1i), and two
\* functions with domains of one size position by position, the domain element
\* before the value (C11): s = <<2>> and DOMAIN m = {2, 4}. Append makes the
\* literals sequences (a set of <<1, 1>> and <<5>> is refused as tuples, T2).
EXTENDS Naturals, Sequences
VARIABLES s, m
Init == /\ s = CHOOSE q \in {Append(<<1>>, 1), Append(<<>>, 5), Append(<<>>, 2)} : TRUE
        /\ m = CHOOSE f \in {[i \in {3, 4} |-> IF i = 3 THEN 1 ELSE 0],
                             [i \in {2, 4} |-> IF i = 2 THEN 5 ELSE 0]} : TRUE
Next == UNCHANGED <<s, m>>
Picked == s = <<2>> /\ DOMAIN m = {2, 4}
====
