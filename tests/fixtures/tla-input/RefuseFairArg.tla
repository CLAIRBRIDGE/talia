---------------------------- MODULE RefuseFairArg ----------------------------
\* Fairness on an action whose argument reads the state, where the import
\* cannot show that each step of the formula is a step of Next (census TMP4):
\* a primed argument; an integer, which can leave the set 0..2 that Next takes
\* it from (x reaches 3, where Inc(3) is enabled and no step of Next takes it);
\* held[p], which can hold v2 where Next gives back only subsets of Few; an
\* action that Next does not take.
EXTENDS Naturals
CONSTANTS Procs, Vals, Few
VARIABLES held, x
vars == <<held, x>>
Init == held = [p \in Procs |-> {}] /\ x = 0
Take(p, S) ==
  /\ S # {} /\ S \subseteq Vals \ UNION {held[q] : q \in Procs}
  /\ held' = [held EXCEPT ![p] = @ \cup S]
  /\ UNCHANGED x
Give(p, S) ==
  /\ S # {} /\ S \subseteq held[p]
  /\ held' = [held EXCEPT ![p] = @ \ S]
  /\ UNCHANGED x
Lose(p, S) == S # {} /\ held' = [held EXCEPT ![p] = {}] /\ UNCHANGED x
Inc(n) == x = n /\ x' = x + 1 /\ UNCHANGED held
Next ==
  \/ \E p \in Procs, S \in SUBSET Vals : Take(p, S)
  \/ \E p \in Procs, S \in SUBSET Few : Give(p, S)
  \/ \E n \in 0..2 : Inc(n)
SpecPrimed == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Give(p, held'[p]))
SpecInt == Init /\ [][Next]_vars /\ WF_vars(Inc(x))
SpecFew == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Give(p, held[p]))
SpecLose == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Lose(p, held[p]))
Done == <>(x = 3)
=============================================================================
