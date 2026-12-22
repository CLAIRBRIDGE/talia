---- MODULE IonC ----
\* Fixture (intern.rs replay): TLC 1.7.4's order of sequences, sets of
\* sets and functions, and whether a CHOOSE over a set that TLC keeps in a lazy
\* form ([S -> T], SUBSET S, a set of records, S \X T, a filter) picks in the
\* normalized order. IonC.cfg: Nodes = {mb, ma} (cfg order: mb before ma);
\* "cs2" is written before "cs1". "Ord" lists the elements by repeated CHOOSE;
\* "Nrm" is the same set made explicit by an image {x : x \in S} (normalized).
\* Run 1 (03:17): semantic error, no Naturals for ..; Naturals added, predictions unchanged.
\* Written predictions (sequences and sets: length / size first, then element
\* by element; functions with one domain: value by value in domain order):
\*   C1 <<"C1", <<<<>>, <<"cs2">>, <<"cs1">>, <<"cs2", "cs1">>, <<"cs1", "cs1">>>>>>
\*   C1i <<"C1i", <<<<5>>, <<1, 1>>>>>>
\*   C2 <<"C2", <<{}, {"cs2"}, {"cs1"}, {"cs2", "cs1"}>>>>   (TLC prints sets normalized)
\*   C2i <<"C2i", <<{9}, {1, 2}>>>>
\*   C3 [Nodes -> Nodes], lazy and normalized the same (H-norm):
\*      <<"C3", Ord(lazy) = Ord(Nrm), first (mb :> mb @@ ma :> mb)>>
\*   C4 [1..2 -> {"cs1","cs2"}]: <<<<"cs2","cs2">>, <<"cs2","cs1">>, <<"cs1","cs2">>, <<"cs1","cs1">>>> both
\*   C5 SUBSET {"cs1","cs2"}: {}, {"cs2"}, {"cs1"}, {"cs2","cs1"} both
\*   C6 [fa : {"cs1","cs2"}, fb : {1, 2}]: fa first written here (before fb):
\*      [fa|->"cs2",fb|->1], [fa|->"cs2",fb|->2], [fa|->"cs1",fb|->1], [fa|->"cs1",fb|->2] both
\*   C7 {"cs1","cs2"} \X {1, 2}: <<"cs2",1>>, <<"cs2",2>>, <<"cs1",1>>, <<"cs1",2>> both
\*   C8 {x \in {"cs1","cs2","cs3"} : x # "cs3"}: "cs2", "cs1" both ("cs3" last written)
\*   C9 functions with different domains of one size: interleaved (native's
\*      rule) <<(2 :> 5 @@ 4 :> 0), (2 :> 9 @@ 3 :> 0)>>; domains first:
\*      <<(2 :> 9 @@ 3 :> 0), (2 :> 5 @@ 4 :> 0)>>. No prediction between the two
\*      (the source was not read for functions).
\*   C10 [Nodes -> SUBSET Nodes] (MCReachable): lazy = normalized, first
\*      (mb :> {} @@ ma :> {}); C10c (some value not empty), both forms:
\*      (mb :> {} @@ ma :> {mb})
EXTENDS Naturals, TLC, Sequences
CONSTANT Nodes
S2 == "cs2"
S1 == "cs1"
S3 == "cs3"
RECURSIVE Ord(_)
Ord(S) == IF S = {} THEN <<>>
          ELSE LET x == CHOOSE y \in S : TRUE IN <<x>> \o Ord(S \ {x})
Nrm(S) == {x : x \in S}
Show(tag, L) == PrintT(<<tag, Ord(L) = Ord(Nrm(L)), Ord(L), Ord(Nrm(L))>>)
ASSUME PrintT(<<"C1", Ord({<<S1, S1>>, <<S1>>, <<>>, <<S2>>, <<S2, S1>>})>>)
ASSUME PrintT(<<"C1i", Ord({<<1, 1>>, <<5>>})>>)
ASSUME PrintT(<<"C2", Ord({{S1}, {S2}, {S1, S2}, {}})>>)
ASSUME PrintT(<<"C2i", Ord({{1, 2}, {9}})>>)
ASSUME Show("C3", [Nodes -> Nodes])
ASSUME Show("C4", [1..2 -> {S1, S2}])
ASSUME Show("C5", SUBSET {S1, S2})
ASSUME Show("C6", [fa : {S1, S2}, fb : {1, 2}])
ASSUME Show("C7", {S1, S2} \X {1, 2})
ASSUME Show("C8", {x \in {S1, S2, S3} : x # S3})
ASSUME PrintT(<<"C9", Ord({(2 :> 9 @@ 3 :> 0), (2 :> 5 @@ 4 :> 0)})>>)
\* C11 (after run 2, which gave C9 as interleaved or values-first): interleaved gives
\*   <<(2 :> 5 @@ 4 :> 0), (3 :> 1 @@ 4 :> 0)>>; values first gives the other order.
ASSUME PrintT(<<"C11", Ord({(3 :> 1 @@ 4 :> 0), (2 :> 5 @@ 4 :> 0)})>>)
ASSUME Show("C10", [Nodes -> SUBSET Nodes])
ASSUME PrintT(<<"C10c", CHOOSE f \in [Nodes -> SUBSET Nodes] : \E n \in Nodes : f[n] # {},
                CHOOSE f \in Nrm([Nodes -> SUBSET Nodes]) : \E n \in Nodes : f[n] # {}>>)
====
