---- MODULE SumNilLazy ----
\* A checked read where TLC evaluates a set lazily:
\* TLC 1.7.4 answers TRUE for p1 \in ({p1} \cup mv), mv a model value, with no
\* stop (measured). The import does not narrow temp[p] there: refused.
CONSTANTS Proc, defaultInitValue
\* @talia type Temp = Unset as defaultInitValue | Many(Set(Proc)) by kind
\* @talia: Map(Proc, Temp)
VARIABLE temp
Init == temp = [p \in Proc |-> defaultInitValue]
Next == UNCHANGED temp
Inv == \A p \in Proc : p \in ({p} \cup temp[p])
====
