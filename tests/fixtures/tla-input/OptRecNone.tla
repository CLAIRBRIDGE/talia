---- MODULE OptRecNone ----
\* A declared record type that no value of the spec builds: r stays NoVal. The
\* import still writes the record type of Option([a: Int]). 2 states.
EXTENDS Naturals
CONSTANT
  \* @talia none
  NoVal
VARIABLES
  x,
  \* @talia: Option([a: Int])
  r
Init == x = 0 /\ r = NoVal
Next == x' = 1 - x /\ UNCHANGED r
Empty == r = NoVal
Small == x < 2
====
