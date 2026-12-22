------------------------------ MODULE ParamLib ------------------------------
(* A constant module instanced with parameters by ParamInst.tla.            *)
(* Id reads K; Plus reads K only through Id; Fixed reads no      *)
(* parameter; Bounded reads Seq, which the cfg replaces; At can stop. Cap and *)
(* CapLet bind m, the name that ParamInst passes as K (capture check).         *)
EXTENDS Naturals, Sequences
CONSTANTS F, K, Nodes
\* TLC 1.7.4 does not check an ASSUME of a module instanced with parameters.
ASSUME Never == 1 = 2
Id == K
Plus(a) == a + Id
Fixed == 7
Good == /\ Plus(1) = K + 1
        /\ F \in [Nodes -> Nodes]
        /\ Fixed = 7
Bounded == \A p \in Seq(Nodes) : Len(p) <= 1
At == F[K]
Cap == \A m \in Nodes : m = K
CapLet == LET m == 2 IN m = K
=============================================================================
