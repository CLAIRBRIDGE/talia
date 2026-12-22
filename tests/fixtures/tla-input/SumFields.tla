---- MODULE SumFields ----
\* A sum type by fields: the field set of each record
\* selects its constructor.
EXTENDS Naturals
\* @talia type Packet = Data(src: Int, payload: Int) | Ack(src: Int) by fields
\* @talia: Packet
VARIABLE pkt
Init == pkt = [src |-> 0, payload |-> 1]
Next == \/ /\ pkt = [src |-> pkt.src, payload |-> 1]
           /\ pkt.src < 2
           /\ pkt' = [src |-> pkt.src + 1]
        \/ /\ pkt # [src |-> 2]
           /\ pkt = [src |-> pkt.src]
           /\ pkt' = [src |-> pkt.src, payload |-> 1]
Small == pkt.src <= 2
NotAck == pkt # [src |-> 1]
Bad == pkt.payload = 1
====
