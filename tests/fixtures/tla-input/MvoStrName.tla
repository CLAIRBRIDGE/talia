---- MODULE MvoStrName ----
\* A cfg string and a cfg model value with the same text share one place in
\* TLC 1.7.4's order.
\* MvoStrName.cfg: Tag = "b" comes before S = {a, b}, so TLC orders S as b, a,
\* the CHOOSE gives b = B, and PicksB holds (1 state). MvoStrNameStr.cfg: the
\* same with the kinds swapped. Before the repair the import counted them apart
\* and picked a (PicksB violated). MvoStrNameOk.cfg writes S first (B = a).
CONSTANTS Tag, S, B
VARIABLE x
Init == x = CHOOSE s \in S : TRUE
Next == x' = x
PicksB == x = B /\ Tag = Tag
====
