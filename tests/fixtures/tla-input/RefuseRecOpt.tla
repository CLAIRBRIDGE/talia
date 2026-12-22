---- MODULE RefuseRecOpt ----
\* The nearest unsafe forms of RecOpt. Mix reads m.v as an integer before the
\* literal writes the Option val into v: the field is an integer first, and a
\* checked read at the write would stop where TLC stores NoVal. GotK filters by
\* a parameter k: no string fact, so m.v of a Stop record is not proved.
EXTENDS Naturals
CONSTANT NoVal
VARIABLES val, msgs
Vals == {1, 2}
Kind == "data"
Msg == [kind : {Kind}, v : Vals]
Stop == [kind : {"stop"}]
TypeOK == /\ val \in Vals \cup {NoVal}
          /\ msgs \subseteq Msg \cup Stop
Init == val = NoVal /\ msgs = {}
Set(x) == val' = x /\ UNCHANGED msgs
Send == /\ val # NoVal
        /\ msgs' = msgs \cup {[kind |-> Kind, v |-> val]}
        /\ UNCHANGED val
Halt == msgs' = msgs \cup {[kind |-> "stop"]} /\ UNCHANGED val
Mix == /\ \E m \in msgs : m.kind = Kind /\ m.v > 1
       /\ msgs' = msgs \cup {[kind |-> Kind, v |-> val]}
       /\ UNCHANGED val
DataK(k) == {x \in msgs : x.kind = k}
Next == (\E x \in Vals : Set(x)) \/ Send \/ Halt
NextMix == (\E x \in Vals : Set(x)) \/ Mix \/ Halt
GotK == \A m \in DataK(Kind) : m.v \in Vals
====
