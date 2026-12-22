---- MODULE SigMeasureReverse ----
EXTENDS Integers
VARIABLE x
RECURSIVE Count(_, _)
\* @talia: decreases hi - lo
\* @talia: (lo: Int, hi: Int) -> Int
Count(lo, hi) == IF lo >= hi THEN 0 ELSE 1 + Count(lo + 1, hi)
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == Count(0, x) = x
====
