---- MODULE SumDomScope ----
\* The read inside a binder whose domain is the same value is proven not to stop only inside
\* that binder's body. Each Next writes x' = IF \E q \in s : q = k THEN {} ELSE {k} (or m[p])
\* before the later condition k = p2, with s Unset: TLC enumerates s at once and stops
\* (measured; x' = s \ {k} does not stop, TLC keeps that set lazily). A domain read elsewhere
\* (the other branch of an IF, a caller, an unused LET, a second binder of the same name) or
\* a read under a prime is not that proof, so the import refuses the write (the WRITE rule).
\*
\*
CONSTANTS Proc, defaultInitValue, p1, p2
MCProc == {p1, p2}
\* @talia type Temp = Unset as defaultInitValue | Many(Set(Proc)) by kind
\* @talia: Temp
VARIABLE s
\* @talia: Temp
VARIABLE t
\* @talia: Map(Proc, Temp)
VARIABLE m
VARIABLE x
Init == s = defaultInitValue /\ t = {p1} /\ m = [p \in Proc |-> defaultInitValue] /\ x = {}
InitP == s = {p1} /\ t = {p1} /\ m = [p \in Proc |-> defaultInitValue] /\ x = {}
Same == UNCHANGED <<s, t, m, x>>
\* The domain in the THEN branch, the read in the ELSE branch.
NextIf == \/ /\ IF x # {} THEN \E j \in s : x' = {j}
                          ELSE \E k \in t : /\ x' = IF \E q \in s : q = k THEN {} ELSE {k}
                                            /\ k = p2
             /\ UNCHANGED <<s, t, m>>
          \/ Same
\* The domain in the caller's other branch, the read in a called definition.
Take(k) == /\ x' = IF \E q \in s : q = k THEN {} ELSE {k}
           /\ k = p2
NextDef == \/ /\ IF x # {} THEN \E j \in s : x' = {j}
                           ELSE \E k \in t : Take(k)
              /\ UNCHANGED <<s, t, m>>
           \/ Same
\* The domain in a LET definition that TLC never evaluates.
NextLet == \/ /\ LET a == CHOOSE j \in s : TRUE
                 IN \E k \in t : /\ x' = IF \E q \in s : q = k THEN {} ELSE {k}
                                 /\ k = p2
              /\ UNCHANGED <<s, t, m>>
           \/ Same
\* The domain m[p] of one binder p, the read m[p] under a second binder p.
NextTwin == \/ /\ IF x # {} THEN \E p \in Proc : \E j \in m[p] : x' = {j}
                            ELSE \E p \in Proc : \E k \in t : /\ x' = IF \E q \in m[p] : q = k THEN {} ELSE {k}
                                                              /\ k = p2
               /\ UNCHANGED <<s, t, m>>
            \/ Same
\* The read under a prime: s' is Unset, the domain s is not.
NextPrime == \/ /\ s' = defaultInitValue
                /\ \E j \in s : /\ x' = (IF \E q \in s : q = j THEN {} ELSE {j})'
                                /\ j = p2
                /\ UNCHANGED <<t, m>>
             \/ Same
\* The read in a LET value, used under a prime: the value is taken in the successor.
NextPrimeLet == \/ /\ s' = defaultInitValue
                   /\ \E j \in s : LET w == IF \E q \in s : q = j THEN {} ELSE {j}
                                   IN /\ x' = w'
                                      /\ j = p2
                   /\ UNCHANGED <<t, m>>
                \/ Same
\* The read in an argument, used under a prime in the called definition.
Put(v, j) == /\ x' = v'
             /\ j = p2
NextPrimeArg == \/ /\ s' = defaultInitValue
                   /\ \E j \in s : Put(IF \E q \in s : q = j THEN {} ELSE {j}, j)
                   /\ UNCHANGED <<t, m>>
                \/ Same
Inv == TRUE
====
