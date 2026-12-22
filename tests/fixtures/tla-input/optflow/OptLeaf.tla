---- MODULE OptLeaf ----
(* Each set class that the import admits, tested with the model value NoVal   *)
(* at the initial state: TLC answers FALSE for an untyped model value     *)
(* (modelValueMember), so each invariant is violated there. *)
EXTENDS Integers, Sequences
CONSTANT NoVal
VARIABLES vi, vs, vq, vf, vr, vt
Init == vi = NoVal /\ vs = NoVal /\ vq = NoVal /\ vf = NoVal /\ vr = NoVal /\ vt = NoVal
Next == UNCHANGED <<vi, vs, vq, vf, vr, vt>>
InInt == vi \in Int
InNat == vi \in Nat
InStr == vs \in STRING
InSeq == vq \in Seq(Nat)
InFn == vf \in [{0} -> Nat]
InRec == vr \in [a : Nat]
InTup == vt \in Nat \X Nat
InFilter == vi \in {n \in Nat : n > 0}
InCap == vi \in Nat \cap Int
InDiff == vi \in Int \ Nat
InUnion == vi \in UNION {Nat}
====
