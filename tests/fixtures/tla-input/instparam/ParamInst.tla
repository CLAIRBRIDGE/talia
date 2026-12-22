------------------------------ MODULE ParamInst ------------------------------
(* P(F, K) == INSTANCE of a constant module.                                  *)
EXTENDS Naturals, Sequences
CONSTANTS Nodes, Fn
VARIABLE x
P(F, K) == INSTANCE ParamLib
Fs == [Nodes -> Nodes]
Ident == [n \in Nodes |-> n]
One(S) == UNION {[1 .. n -> S] : n \in 0 .. 1}
Two(S) == UNION {[1 .. n -> S] : n \in 0 .. 2}
Init == x = 0
Next == x' = (x + 1) % 3
\* Each argument gives its own value of Id (TLC computes P(1)!Id and P(2)!Id).
InvGood == \A f \in Fs : \A k \in Nodes : P(f, k)!Good /\ P(f, k)!Id = k
InvPer == \A k \in Nodes : P(Fn, k)!Id = k
InvBounded == \A k \in Nodes : P(Fn, k)!Bounded
InvBad == \A f \in Fs : \A k \in Nodes : P(f, k)!Id = 1
\* Each m of Cap and CapLet is ParamLib's own; K is the m of ParamInst.
InvCap == \A m \in Nodes : P(Fn, m)!Cap
InvCapLet == \A m \in Nodes : P(Fn, m)!CapLet
InvCapSome == \E m \in Nodes : P(Fn, m)!CapLet
InvStop == \A k \in {1, 9} : P(Fn, k)!At \in Nodes
=============================================================================
