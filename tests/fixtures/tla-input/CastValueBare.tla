---- MODULE CastValueBare ----
EXTENDS Integers
CONSTANT Node
\* @talia type Location = Floor(Int) | Car(Node) by kind
VARIABLE v
Init == v = 0
Next == v' = (IF v = 0 THEN 1 ELSE CHOOSE n \in Node : TRUE)
Inv == v = 0 \/ v = 1 \/ v \in Node
NeverNode == v \notin Node
====
