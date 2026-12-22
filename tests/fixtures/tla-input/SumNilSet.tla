---- MODULE SumNilSet ----
\* A fieldless constructor and the set reads of a sum by kind: temp[p] is
\* defaultInitValue (Unset) or a set of processes (Many). The domain of \E reads the set
\* of Many, with a checked read. The read of temp[p] inside the \E over temp[p] cannot
\* stop (its domain was read first), so the write before the later condition j # p is
\* admitted. Bad reads temp[p] on the left of \ with no such domain: refused
\* (SumNilSetStop.cfg). Proc is the cfg substitution Proc <- MCProc, a set of model
\* values.
CONSTANTS Proc, defaultInitValue, p1, p2
MCProc == {p1, p2}
\* @talia type Temp = Unset as defaultInitValue | One(Proc) | Many(Set(Proc)) by kind
\* @talia: Map(Proc, Temp)
VARIABLE temp
Init == temp = [p \in Proc |-> defaultInitValue]
Fill(p) == temp[p] = defaultInitValue /\ temp' = [temp EXCEPT ![p] = Proc \ {p}]
Take(p) == /\ temp[p] # defaultInitValue
           /\ temp[p] # {}
           /\ \E j \in temp[p] : /\ temp' = [temp EXCEPT ![p] = temp[p] \ {j}]
                                /\ j # p
Next == \E p \in Proc : Fill(p) \/ Take(p)
NotEmpty == \A p \in Proc : temp[p] # {}
Other == \A p \in Proc : temp[p] # {p}
Bad == \A p \in Proc : (temp[p] \ {p}) = {}
====
