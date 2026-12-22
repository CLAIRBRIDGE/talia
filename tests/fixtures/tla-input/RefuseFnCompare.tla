---------------------------- MODULE RefuseFnCompare ----------------------------
(* A function compared with a record: TLC 1.7.4 compares the graphs (TRUE    *)
(* here); Talia cannot compare them, so the import stops at the line.    *)
(*                                                                       *)
VARIABLE x
Init == x = [s \in {"a"} |-> 1]
Next == UNCHANGED x
Inv == x = [a |-> 1]
================================================================================
