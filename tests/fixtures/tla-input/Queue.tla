-------------------------------- MODULE Queue --------------------------------
(* Sequences: <<>>, Append, Head, Tail, Len, and s[i] (one-based in TLA+).    *)
EXTENDS Naturals, Sequences
CONSTANT Cap
VARIABLES q, taken
Init == q = <<>> /\ taken = 0
Put == Len(q) < Cap /\ q' = Append(q, Len(q) + taken) /\ UNCHANGED taken
Get == Len(q) > 0 /\ q' = Tail(q) /\ taken' = (taken + 1) % 3
Next == Put \/ Get
TypeOK == q \in Seq(Nat) /\ Len(q) <= Cap
FirstSmall == Len(q) > 0 => Head(q) <= q[Len(q)]
==============================================================================
