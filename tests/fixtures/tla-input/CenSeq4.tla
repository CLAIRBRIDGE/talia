---- MODULE CenSeq4 ----
\* Census SEQ4, STR1: a tuple as a fixed-size value, and strings as values.
EXTENDS Naturals
VARIABLE t
Init == t = <<0, "off">>
Next == t[1] < 2 /\ t' = IF t[2] = "off" THEN <<t[1] + 1, "on">> ELSE <<t[1], "off">>
Inv == t[2] \in {"on", "off"} /\ t[1] <= 2
====
