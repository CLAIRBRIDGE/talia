---- MODULE FileMeasureNegativeComment ----
EXTENDS Integers
VARIABLE x
RECURSIVE Count(_, _)
\* @talia: decreases hi - lo - 10
Count(lo, hi) == IF lo >= hi THEN 0 ELSE 1 + Count(lo + 1, hi)
Init == x = 0
Next == x < 6 /\ x' = x + 1
Span == Count(0, x) = x
Small == Count(0, x) < 3
====
