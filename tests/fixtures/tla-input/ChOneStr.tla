---- MODULE ChOneStr ----
\* A CHOOSE over strings with exactly one element
\* that meets its condition. The import writes the one element and a run-time
\* check; the order of the strings does not decide anything.
VARIABLE dir
Directions == {"left", "right"}
Init == dir = "left"
Next == dir' = CHOOSE d \in Directions : d # dir
Both == dir \in Directions
====
