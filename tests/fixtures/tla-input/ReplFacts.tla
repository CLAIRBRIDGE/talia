---- MODULE ReplFacts ----
\* A field read guarded by a filter on the tag: the cfg replaces the filter by the
\* whole set, so val is read on a record that lacks it (a place where TLC stops).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Recs == {[type |-> "b"], [type |-> "a", val |-> 2]}
Tagged == {m \in Recs : m.type = "a"}
MCTagged == Recs
TaggedOf(n) == {m \in Recs : m.type = "a" /\ n > 0}
MCTaggedOf(n) == Recs
TagAll == x >= 0 /\ \A r \in Tagged : r.val = 2
TagAllOf == x >= 0 /\ \A r \in TaggedOf(1) : r.val = 2
====
