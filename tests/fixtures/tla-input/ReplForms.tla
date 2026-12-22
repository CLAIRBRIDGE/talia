---- MODULE ReplForms ----
\* ReplQuant with other forms of the replaced name: a declared CONSTANT (TLC wants
\* a constant-level target there), the standard operator Nat, an operator with a
\* parameter (one cfg file each).
EXTENDS Naturals
CONSTANT Chk
VARIABLE x
MCChk == CASE 1 = 2 -> TRUE
MCNat == CASE x = 5 -> {3}
Ok(s) == TRUE
MCOk(s) == CASE x = 5 -> s # "beta"
Init == x = 0
Next == x' = 1 - x
InvConst == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ Chk
InvNat == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ 3 \in Nat
InvParam == x >= 0 /\ \A s \in {"zeta", "alpha"} : s # "zeta" /\ Ok(s)
====
