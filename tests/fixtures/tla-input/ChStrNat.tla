---- MODULE ChStrNat ----
\* TLC meets "a" as an identifier of Naturals before it
\* meets any string, so CHOOSE takes "a" before "zz" although the text writes
\* "zz" first (probes PS1 Q7, PS4). Two elements meet the condition: the import
\* writes the one-element form, which stops at run time.
EXTENDS Naturals
VARIABLE s
Init == s = CHOOSE w \in {"zz", "a"} : TRUE
Next == UNCHANGED s
IsA == s = "a"
====
