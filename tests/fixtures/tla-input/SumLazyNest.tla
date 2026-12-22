---- MODULE SumLazyNest ----
\* A checked read one level below a position where TLC evaluates a set lazily:
\* temp[p] is Unset, and each invariant reads it on the left of a \ that is
\* itself in a lazy position, through an IF, a LET, a definition or an operator
\* argument.
CONSTANTS Proc, defaultInitValue
\* @talia type Temp = Unset as defaultInitValue | Many(Set(Proc)) by kind
\* @talia: Map(Proc, Temp)
VARIABLE temp
Init == temp = [p \in Proc |-> defaultInitValue]
Next == UNCHANGED temp
Rest(q) == temp[q] \ {q}
Has(q, S) == q \in ({q} \cup S)
InvCup == \A p \in Proc : p \in ({p} \cup (temp[p] \ {p}))
InvRight == \A p \in Proc : ({} \ (temp[p] \ {p})) = {}
InvIf == \A p \in Proc : p \in ({p} \cup (IF p # p THEN {} ELSE temp[p] \ {p}))
InvLet == \A p \in Proc : p \in ({p} \cup (LET r == temp[p] \ {p} IN r))
InvDef == \A p \in Proc : p \in ({p} \cup Rest(p))
InvArg == \A p \in Proc : Has(p, temp[p] \ {p})
InvEager == \A p \in Proc : ((temp[p] \ {p}) \ {p}) = {}
====
