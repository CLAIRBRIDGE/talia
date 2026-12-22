---- MODULE ExtendsUnused ----
\* EXTENDS Json and CSV, and no operator of them reached: the judge's TLC 1.7.4
\* reads the shipped stub texts, as for IOUtils and SVG (merge gate S2).
EXTENDS Naturals, Json, CSV
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Small == x < 3
====
