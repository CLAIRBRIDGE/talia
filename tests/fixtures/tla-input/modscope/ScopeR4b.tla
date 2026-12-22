\* modscope round-4 case r4b: cfg Len <- MyLen, where the root extends Naturals and TLC (Sequences is LOCAL in TLC) and G has a parameter Len. Talia refuses at the cfg line with the one text. TLC 1.7.4 stops: "the identifier Len does not appear in the specification".
---- MODULE ScopeR4b ----
EXTENDS Naturals, TLC
VARIABLES x
G(Len) == Len
MyLen(s) == 5
Inv == x \in 0..2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
