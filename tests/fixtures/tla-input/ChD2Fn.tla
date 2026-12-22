---- MODULE ChD2Fn ----
\* CHOOSE over the functions of cfg model values.
\* TLC orders them by the domain in cfg order (mb, then ma), then value by value,
\* a set by its size first (probe PC, C10c). The first function with a value
\* that is not empty is (mb :> {} @@ ma :> {mb}): Picked holds in TLC. In the
\* other order of the model values the pick is (ma :> {} @@ mb :> {ma}).
EXTENDS Naturals
CONSTANTS Nodes, A, B
VARIABLE g
Init == g = CHOOSE f \in [Nodes -> SUBSET Nodes] : \E n \in Nodes : f[n] # {}
Next == UNCHANGED g
Picked == g[A] = {} /\ g[B] = {A}
====
