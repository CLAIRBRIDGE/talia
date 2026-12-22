-------------------------------- MODULE Shapes --------------------------------
(* Records of two field sets in one variable (census REC4): a read request    *)
(* [op, adr] and a write request [op, adr, val].                               *)
EXTENDS Naturals
VARIABLES req, count
Reqs == [op : {"Rd"}, adr : 1..2] \cup [op : {"Wr"}, adr : 1..2, val : 0..1]
Init == req = [op |-> "Rd", adr |-> 1] /\ count = 0
Next == /\ count < 3
        /\ count' = count + 1
        /\ \E r \in Reqs : req' = r
TypeOK == req \in Reqs
ReadsHaveNoValue == req.op = "Rd" => req \in [op : {"Rd"}, adr : 1..2]
NotWrite1 == req # [op |-> "Wr", adr |-> 1, val |-> 1]
================================================================================
