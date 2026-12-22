---- MODULE NoneOne ----
\* The control of NoneTwo: a constant
\* beside ONE cfg set of model values only (Nano's Hash \cup {NoHash}) keeps its
\* enum reading: NoHash is one more member of the enum.
EXTENDS Naturals
CONSTANT Hash, NoHash
VARIABLE last
TypeOK == last \in Hash \cup {NoHash}
Init == last = NoHash
Next == \E h \in Hash \cup {NoHash} : h # last /\ last' = h
====
