---- MODULE CenSet10 ----
\* Census SET10, SET11: membership tests in Nat, Int, Seq(S), STRING, [S -> T] and BOOLEAN.
EXTENDS Integers, Sequences
VARIABLE x, q, w, f, b
Init == x = 0 /\ q = <<>> /\ w = "a" /\ f = [k \in {1, 2} |-> 0] /\ b = FALSE
Next == x' = 1 - x /\ q' = (IF q = <<>> THEN <<1>> ELSE <<>>) /\ w' = w /\ f' = [f EXCEPT ![1] = x'] /\ b' = ~b
Inv == x \in Nat /\ -x \in Int /\ q \in Seq({1}) /\ w \in STRING /\ f \in [{1, 2} -> {0, 1}] /\ b \in BOOLEAN
====
