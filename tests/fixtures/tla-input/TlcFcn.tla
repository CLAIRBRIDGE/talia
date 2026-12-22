---------------------------- MODULE TlcFcn ----------------------------
\* The operators :> and @@ of the module TLC.
EXTENDS Naturals, Sequences, TLC
VARIABLES f, n
Keys == {"a", "b", "c"}
Init == /\ f = "a" :> 0 @@ "b" :> 1
        /\ n = 0
Next == /\ n < 3
        /\ \E k \in Keys : f' = (k :> n + 1) @@ f
        /\ n' = n + 1
Small == DOMAIN f \subseteq Keys
Wins == ("a" :> 7 @@ "a" :> 8)["a"] = 7 /\ f["a"] \in 0..3
Same == (1 :> 2 @@ 3 :> 4) = [x \in {1, 3} |-> x + 1]
SeqMix == Len(<<5>> @@ (2 :> 6)) = 2
========================================================================
