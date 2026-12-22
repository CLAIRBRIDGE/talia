-------------------------------- MODULE Measure --------------------------------
(* The decreases measure: two that the text proves (a                        *)
(* division with a base case on it; a call on a range below the key) and one *)
(* that a @talia comment gives.                                              *)
EXTENDS Integers
VARIABLE x
RECURSIVE Bits(_)
Bits(m) == IF m = 0 THEN 0 ELSE (m % 2) + Bits(m \div 2)
RECURSIVE Count(_, _)
\* @talia: decreases hi - lo
Count(lo, hi) == IF lo >= hi THEN 0 ELSE 1 + Count(lo + 1, hi)
Init == x = 0
Next == x < 6 /\ x' = x + 1
Reach == LET R[b \in 0..6] == b = 0 \/ \E c \in -1..(b - 1) : c # -1 /\ R[c]
         IN  R[x]
Ones == Bits(x) <= 2
Span == Count(0, x) = x
Small == Bits(x) < 2
================================================================================
