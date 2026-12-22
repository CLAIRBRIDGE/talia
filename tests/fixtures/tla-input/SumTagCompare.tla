---- MODULE SumTagCompare ----
\* A comparison of a sum by tag with a record whose tag names another
\* constructor than its field set: the
\* import refuses the record; it does not compare it. TLC: Inv holds, 1 state.
CONSTANT Adr
\* @talia type Req = Rd(adr: Adr) as "Rd" | Wr(adr: Adr, val: Adr) as "Wr" by tag op
\* @talia: Req
VARIABLE x
Init == x = [op |-> "Rd", adr |-> CHOOSE a \in Adr : TRUE]
Next == UNCHANGED x
Inv == x # [op |-> "Wr", adr |-> CHOOSE a \in Adr : TRUE]
====
