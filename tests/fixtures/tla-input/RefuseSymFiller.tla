--------------------------- MODULE RefuseSymFiller ----------------------------
(* Records of two field sets: the record without `from` needs a filler of the   *)
(* type of Proc, and Proc is a SYMMETRY set: refused at the record.            *)
EXTENDS Naturals, TLC
CONSTANTS Proc
VARIABLE msgs
Init == msgs = {}
Next == \/ \E p \in Proc : msgs' = msgs \cup {[type |-> "a", from |-> p]}
        \/ msgs' = msgs \cup {[type |-> "b"]}
Sym == Permutations(Proc)
================================================================================
