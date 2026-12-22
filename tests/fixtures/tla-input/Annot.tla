--------------------------------- MODULE Annot ---------------------------------
(* Annotations in comments. seen stays empty, so only its                     *)
(* annotation tells its type; Set(Server) names the enum of the model values  *)
(* of Node.                                                                    *)
EXTENDS Naturals
\* @talia: Set(Server)
CONSTANT Node
VARIABLES
  \* @talia: Set(Int)
  seen,
  \* @talia: Map(Node, Bool)
  up
\* @talia: (n: Node) -> Bool
IsUp(n) == up[n]
Init == seen = {} /\ up = [n \in Node |-> FALSE]
Next == \E n \in Node : ~IsUp(n) /\ up' = [up EXCEPT ![n] = TRUE] /\ UNCHANGED seen
Empty == seen = {}
SomeDown == \E n \in Node : ~IsUp(n)
================================================================================
