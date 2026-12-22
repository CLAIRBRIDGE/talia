---- MODULE CastSumRight ----
EXTENDS Integers
CONSTANT Node
\* @talia type Location = Floor(Int) | Car(Node) by kind
VARIABLE v
Init == v = (* @talia: Location *) 0
Next == v' = (* @talia: Location *) (IF v = 0 THEN 1 ELSE CHOOSE n \in Node : TRUE)
Inv == (* @talia: Location *) v = 0 \/ v = 1 \/ v \in Node
====
