---- MODULE SumTagSet ----
\* A record set of a sum by tag whose tag field holds two tags: TLC has 2
\* initial states, one per tag, and the one with "Wr" violates Inv. Rd's field
\* set is the only one that matches.
CONSTANT Adr
\* @talia type Req = Rd(adr: Adr) as "Rd" | Wr(adr: Adr, val: Adr) as "Wr" by tag op
\* @talia: Req
VARIABLE x
Init == x \in [op : {"Rd", "Wr"}, adr : Adr]
Next == UNCHANGED x
Inv == x.op = "Rd"
====
