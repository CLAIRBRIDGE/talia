------------------------------- MODULE FairArg -------------------------------
\* Fairness on an action of Next whose argument reads the state, as
\* WF_vars(Return(c, alloc[c])) in allocator/SimpleAllocator. Give(p, held[p])
\* returns all that p holds: fair to it, Returns holds. Fair to the whole
\* disjunct \E S : Give(p, S), p may give one value back and take it again for
\* ever: Returns would be violated. SpecGuard is fair only while ~busy[p], and
\* Flip can switch busy for ever: Returns is violated. SpecVacuous is fair to
\* Give(p, free), which is never enabled: Returns is violated (fair to \E S :
\* Give(p, S) with one value, it would hold). SpecNamed is SpecFair through a
\* named formula; SpecStrong is strong. In SpecStutter, Give0(p, {}) is a step
\* that changes nothing: <<Give0>>_vars is not enabled where p holds nothing,
\* so Gets stays violated. SpecBoth adds fairness on each Give(p, S): refused
\* (a fair action with a state argument).
CONSTANTS Procs, Vals
VARIABLES held, busy
vars == <<held, busy>>
free == Vals \ UNION {held[q] : q \in Procs}
Init == held = [p \in Procs |-> {}] /\ busy = [p \in Procs |-> FALSE]
Take(p, S) ==
  /\ S # {} /\ S \subseteq free
  /\ held' = [held EXCEPT ![p] = @ \cup S]
  /\ UNCHANGED busy
Give(p, S) ==
  /\ S # {} /\ S \subseteq held[p]
  /\ held' = [held EXCEPT ![p] = @ \ S]
  /\ UNCHANGED busy
Flip(p) == busy' = [busy EXCEPT ![p] = ~@] /\ UNCHANGED held
Release(p, S) == Give(p, S)
Give0(p, S) ==
  /\ S \subseteq held[p]
  /\ held' = [held EXCEPT ![p] = @ \ S]
  /\ UNCHANGED busy
Next ==
  \/ \E p \in Procs, S \in SUBSET Vals : Take(p, S) \/ Give(p, S)
  \/ \E p \in Procs : Flip(p)
SpecNone == Init /\ [][Next]_vars
SpecFair == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Give(p, held[p]))
SpecGuard ==
  Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(~busy[p] /\ Give(p, held[p]))
SpecVacuous == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Give(p, free))
SpecNamed == Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Release(p, held[p]))
SpecStrong == Init /\ [][Next]_vars /\ \A p \in Procs : SF_vars(Give(p, held[p]))
NextStutter == Next \/ \E p \in Procs, S \in SUBSET Vals : Give0(p, S)
SpecStutter ==
  Init /\ [][NextStutter]_vars /\ \A p \in Procs : WF_vars(Give0(p, held[p]))
SpecBoth ==
  /\ Init /\ [][Next]_vars
  /\ \A p \in Procs : WF_vars(Give(p, held[p]))
  /\ \A p \in Procs, S \in SUBSET Vals : WF_vars(Give(p, S))
Returns == \A p \in Procs : held[p] # {} ~> held[p] = {}
Gets == \A p \in Procs : <>(held[p] # {})
=============================================================================
