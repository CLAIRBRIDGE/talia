-------------------------------- MODULE Procs --------------------------------
(* Model values: a cfg set becomes an enum, and the lone value NoOne joins it. *)
(* Functions over the set, EXCEPT, fairness for each process, and symmetry.   *)
EXTENDS Naturals, TLC
CONSTANTS Proc, NoOne
VARIABLES state, owner
vars == <<state, owner>>
Init == /\ state = [p \in Proc |-> "idle"]
        /\ owner = NoOne
Request(p) == /\ state[p] = "idle"
              /\ state' = [state EXCEPT ![p] = "waiting"]
              /\ UNCHANGED owner
Enter(p) == /\ state[p] = "waiting"
            /\ owner = NoOne
            /\ owner' = p
            /\ state' = [state EXCEPT ![p] = "critical"]
Leave(p) == /\ state[p] = "critical"
            /\ owner' = NoOne
            /\ state' = [state EXCEPT ![p] = "idle"]
Next == \E p \in Proc : Request(p) \/ Enter(p) \/ Leave(p)
Spec == Init /\ [][Next]_vars /\ \A p \in Proc : WF_vars(Leave(p))
Mutex == \A p, q \in Proc : (state[p] = "critical" /\ state[q] = "critical") => p = q
OwnerOK == owner = NoOne \/ state[owner] = "critical"
Released == \A p \in Proc : (state[p] = "critical") ~> (state[p] = "idle")
Perms == Permutations(Proc)
==============================================================================
