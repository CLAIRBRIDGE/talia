---- MODULE OptPart ----
(* Parts of a SUBSET value for an Option value whose payload is a set  *)
(* TLC stops on the model value in a SUBSET                               *)
(* value; the import admits a closed list of forms (emit/opt_subset.rs)   *)
(* and refuses the rest.                                                  *)
EXTENDS Integers, Sequences
CONSTANT NoSet
VARIABLES q, r, s
Init == q = NoSet /\ r = [a |-> NoSet, n |-> 0] /\ s = <<>>
Next == Len(s) < 1 /\ s' = Append(s, q) /\ UNCHANGED <<q, r>>
InRec == r \in [a : SUBSET Nat, n : Nat]
InSeq == s \in Seq(SUBSET Nat)
====
