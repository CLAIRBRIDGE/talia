---- MODULE RefuseMutFacts ----
\* Field reads that a fact does not make safe (rule e; the mutation test of the
\* importer's proof rules). In each invariant TLC visits "zeta" first, where the
\* \A is FALSE, and never reads the field; native visits "alpha" first and reads
\* val of a record that lacks it. Each read is refused at the outer \A.
\* Changed: an EXCEPT sets kind to "a" on a record without val.
\* Other: the fact is about q, the read is of r.
\* Else: the ELSE branch of IF r.type = "a" reads r.val.
\* Later: the fact comes from a LATER conjunct.
\* Filter: the filter's condition reads q, not its own element m.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Recs == {[type |-> "b"], [type |-> "a", val |-> 1]}
Moved == {[kind |-> "b"], [kind |-> "a", val |-> 1]} \cup {[r EXCEPT !.kind = "a"] : r \in {[kind |-> "b"]}}
Changed == x >= 0 /\ \A s \in {"zeta", "alpha"} :
             s # "zeta" /\ \A r \in Moved : r.kind = "a" => r.val = 1
Other == x >= 0 /\ \A s \in {"zeta", "alpha"} :
           s # "zeta" /\ \A r \in Recs : \A q \in Recs : q.type = "a" => r.val = 1
Else == x >= 0 /\ \A s \in {"zeta", "alpha"} :
          s # "zeta" /\ \A r \in Recs : IF r.type = "a" THEN r.val = 1 ELSE r.val = 2
Later == x >= 0 /\ \A s \in {"zeta", "alpha"} :
           s # "zeta" /\ \A r \in Recs : r.val = 1 /\ r.type = "a"
Filter == x >= 0 /\ \A s \in {"zeta", "alpha"} :
            s # "zeta" /\ \A q \in Recs : \A r \in {m \in Recs : q.type = "a"} : r.val = 1
====
