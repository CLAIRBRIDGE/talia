------------------------------ MODULE FnParam ------------------------------
(* f[n] where f is an operator parameter and every call passes a function with *)
(* the DOMAIN Nodes; the key n is bound in Nodes.                              *)
EXTENDS Naturals
CONSTANT Nodes
VARIABLE x
Fs == [Nodes -> SUBSET Nodes]
G == [n \in {1} |-> {1}]
Has(f, m) == \A n \in Nodes : m \in f[n]
\* The check of \A S starts inside Has2, where f is a parameter of the emitter.
Has2(f) == \A S \in SUBSET Nodes : \A n \in S : f[n] \subseteq Nodes
Init == x = 0
Next == x' = 1 - x
InvTrue == \A f \in Fs : \A m \in Nodes : Has(f, m) \/ ~Has(f, m)
InvFalse == \A f \in Fs : \E m \in Nodes : Has(f, m)
InvStop == Has(G, 1)
InvTwo == (\A f \in Fs : Has(f, 1) \/ TRUE) /\ Has(G, 1)
InvInside == \A f \in Fs : Has2(f)
InvKey == \A f \in [{1} -> SUBSET Nodes] : Has(f, 1)
InvExcept == \A f \in Fs : Has([f EXCEPT ![1] = Nodes], 1) \/ TRUE
=============================================================================
