---- MODULE OptSeq ----
(* A function of sequences of Option values tested against [D -> Seq(S)]  *)
(* TLC tests each element of each                                         *)
(* sequence; NULL is not in Nat.                                          *)
EXTENDS Integers, Sequences
CONSTANT NULL
VARIABLES slot, seen
Init == slot = [i \in 0..1 |-> NULL] /\ seen = [r \in {0} |-> <<>>]
Next == \/ \E i \in 0..1, v \in {1, 2} : slot[i] = NULL /\ slot' = [slot EXCEPT ![i] = v] /\ UNCHANGED seen
        \/ \E i \in 0..1 : Len(seen[0]) < 2 /\ seen' = [seen EXCEPT ![0] = Append(@, slot[i])] /\ UNCHANGED slot
SeenOK == seen \in [{0} -> Seq(Int \cup {NULL})]
SeenNat == seen \in [{0} -> Seq(Nat)]
====
