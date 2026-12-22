---- MODULE SumTagLie ----
\* A record of a sum by tag whose tag field says another constructor than its
\* field set: the record has the
\* fields of Rd and the tag "Wr". TLC keeps the record as written, so Inv holds;
\* the import may not pick Rd by the field set.
CONSTANT Adr
\* @talia type Req = Rd(adr: Adr) as "Rd" | Wr(adr: Adr, val: Adr) as "Wr" by tag op
\* @talia: Req
VARIABLE x
Init == x = [op |-> "Wr", adr |-> CHOOSE a \in Adr : TRUE]
Next == UNCHANGED x
Inv == x.op = "Wr"
====
