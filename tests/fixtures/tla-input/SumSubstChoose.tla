---- MODULE SumSubstChoose ----
\* CHOOSE over the enum of a cfg substitution: the
\* definition lists p3 first, the cfg lists p1 first. The import takes the enum that
\* the earlier path builds for MCProc; TLC judges which value CHOOSE picks. The
\* trace of the violated invariant goes through Free, the fieldless constructor.
CONSTANTS Proc, nobody, p1, p2, p3
MCProc == {p3, p1, p2}
\* @talia type Owner = Free as nobody | Held(Proc) by kind
\* @talia: Owner
VARIABLE owner
Init == owner = nobody
Next == \/ owner = nobody /\ owner' = CHOOSE x \in Proc : TRUE
        \/ owner # nobody /\ owner' = nobody
NotP1 == owner # p1
NotP3 == owner # p3
====
