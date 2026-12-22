------------------------------ MODULE LoneMember -------------------------------
(* A constant whose cfg value is one model value of another constant's set:   *)
(* Root = n1 with n1 in Nodes is one constructor, not two.                    *)
CONSTANTS Nodes, Root
VARIABLE seen
Init == seen = {Root}
Next == \E n \in Nodes : n \notin seen /\ seen' = seen \cup {n}
Inv == Root \in seen
================================================================================
