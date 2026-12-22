---- MODULE ShadowDom ----
\* A parameter and a bound name that have the name of the definition S defined
\* later. TLA+ allows it: the scope of each ends first. The domain proof must not
\* read them as S: after Reset({1}) the DOMAIN of f is {1}, not S.
EXTENDS Naturals
VARIABLES f, y
Reset(S) == f' = [x \in S |-> 0]
ResetB == \E S \in {{1}} : f' = [x \in S |-> 0]
S == {1, 2}
Init == f = [x \in S |-> 0] /\ y = 0
\* TLC tests k = 1 first and takes it; Talia's pick tests every k.
Pick == /\ y' = CHOOSE k \in S : f[k] = 0
        /\ UNCHANGED f
NextOk == \/ Reset({1}) /\ UNCHANGED y
          \/ ResetB /\ UNCHANGED y
          \/ y' = 1 - y /\ UNCHANGED f
Keys == DOMAIN f \subseteq S
NextParam == (Reset({1}) /\ UNCHANGED y) \/ Pick
NextBound == (ResetB /\ UNCHANGED y) \/ Pick
Small == y \in {0, 1}
====
