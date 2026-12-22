---- MODULE SumTagBinder ----
\* A record of a sum by tag that comes from a binder: its tag is not proven at
\* the write, so the import refuses it. TLC: Inv holds, 1 state; a constructor
\* chosen by the field set would be Rd.
CONSTANT Adr
\* @talia type Req = Rd(adr: Adr) as "Rd" | Wr(adr: Adr, val: Adr) as "Wr" by tag op
\* @talia: Req
VARIABLE x
Init == \E r \in [op : {"Wr"}, adr : Adr] : x = r
Next == UNCHANGED x
Inv == x.op = "Wr"
====
