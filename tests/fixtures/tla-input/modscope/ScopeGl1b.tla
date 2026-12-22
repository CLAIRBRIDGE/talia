\* modscope merge-gate case gl1b: the root's own Permutations (the identity) in SYMMETRY. TLC 1.7.4: no error, 4 distinct states.
---- MODULE ScopeGl1b ----
CONSTANT Procs
VARIABLES x
Permutations(S) == {[p \in S |-> p]}
Sym == Permutations(Procs)
Init == x = [p \in Procs |-> 0]
Next == \/ \E p \in Procs : x[p] = 0 /\ x' = [x EXCEPT ![p] = 1]
        \/ (\A p \in Procs : x[p] = 1) /\ UNCHANGED x
Inv == x \in [Procs -> {0, 1}]
====
