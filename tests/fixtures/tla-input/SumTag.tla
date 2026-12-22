---- MODULE SumTag ----
\* A sum type by tag: the records of msg select their
\* constructor by the field type. TLC compares two records by their fields; the
\* import compares two constructors, one for each tag.
EXTENDS Naturals
\* @talia type Msg = Prepare(bal: Int) as "1a" | Promise(bal: Int, val: Int) as "1b" | Done as "end" by tag type
\* @talia: Msg
VARIABLE msg
Init == msg = [type |-> "1a", bal |-> 0]
Next == \/ /\ msg.type = "1a"
           /\ msg' = [type |-> "1b", bal |-> msg.bal, val |-> msg.bal + 1]
        \/ /\ msg.type = "1b"
           /\ msg.val < 3
           /\ msg' = [type |-> "1a", bal |-> msg.val]
        \/ /\ msg.type = "1b"
           /\ msg.val = 3
           /\ msg' = [type |-> "end"]
Low == msg.type = "end" \/ msg.bal <= 3
NotOne == msg # [type |-> "1b", bal |-> 1, val |-> 2]
Bad == msg.val >= 0
====
