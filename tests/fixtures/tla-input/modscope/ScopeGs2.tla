\* modscope merge-gate case gs2: cfg Foo <-[ScopeGs2] MyLen, and the root does not know Foo. Talia refuses at the cfg line with the text of TLC. TLC 1.7.4 stops: "the identifier Foo does not appear in the specification".
---- MODULE ScopeGs2 ----
EXTENDS Naturals
VARIABLES x
MyLen(s) == 5
Inv == MyLen(<<1>>) = 5
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 1 /\ x' = 2
        \/ x = 2 /\ x' = 2
====
