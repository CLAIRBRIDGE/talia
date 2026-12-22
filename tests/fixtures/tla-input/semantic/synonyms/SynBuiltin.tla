---- MODULE SynBuiltin ----
Use == /\ ({1} \times {2}) = ({1} \X {2})
       /\ \lnot FALSE /\ \neg FALSE /\ ~FALSE
       /\ (1 /= 2) /\ (1 # 2)
       /\ (TRUE \equiv TRUE) /\ (TRUE <=> TRUE)
       /\ ({1} \intersect {1}) = ({1} \cap {1})
       /\ ({1} \union {1}) = ({1} \cup {1})
       /\ (TRUE \land TRUE) /\ (FALSE \lor TRUE)
====
