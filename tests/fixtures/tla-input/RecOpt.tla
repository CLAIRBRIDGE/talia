---- MODULE RecOpt ----
\* An Option of rule TR1 inside a record field: the literal
\* field v |-> val holds an Option value, the record set Msg gives v : Vals, so
\* v is Option(Int) and Vals in Msg is the set of Some of its elements. Got reads
\* m.v through the filter Data(n), whose fact m.kind = Kind holds for every
\* argument: Stop records have no v.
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
Data(n) == {x \in msgs : x.kind = Kind /\ x.v # n}
Next == (\E x \in Vals : Set(x)) \/ Send \/ Halt
Got == \A m \in Data(0) : m.v \in Vals
====
