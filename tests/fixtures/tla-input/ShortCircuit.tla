---- MODULE ShortCircuit ----
\* Forms that stop early, each with a CASE that has no true arm at a place that TLC
\* does not reach. TLC and the import agree here: integers, tuples and the model
\* values of the cfg are visited in the same order; a field read is guarded by a
\* tag; /\, \/, =>, IF, and the guard of an action read after every primed variable
\* has a value, stop left to right on both; a
\* write that can stop is followed only by writes (KeepY).
EXTENDS Naturals
CONSTANTS M, A, B
VARIABLES x, y
Init == x = 0 /\ y = 0
KeepY == y' = y
Next == \/ /\ x' = 1 - x
           /\ UNCHANGED y
           /\ x < 5 \/ (CASE x # x -> TRUE)
        \/ /\ x > 5
           /\ x' = (CASE x # x -> 0)
           /\ UNCHANGED y
        \/ /\ x' = (CASE x = 0 -> 1 [] x = 1 -> 0)
           /\ KeepY
Recs == {[type |-> "b"], [type |-> "a", val |-> 1]}
IntAll == x >= 0 /\ \A i \in {3, 1, 2} : i # 1 /\ (CASE i # i -> TRUE)
IntAny == x >= 0 /\ \E i \in 1..3 : i = 1 \/ (CASE i # i -> TRUE)
ModAll == x >= 0 /\ \A p \in M : p # B /\ (CASE p # p -> TRUE)
ProdAll == x >= 0 /\ \A t \in {1, 2} \X {1, 2} : t # <<1, 1>> /\ (CASE t # t -> TRUE)
TagAny == x >= 0 /\ \E r \in Recs : r.type = "a" /\ r.val = 1
TagAll == x >= 0 /\ \A r \in {m \in Recs : m.type = "a"} : r.val = 1
TagImp == x >= 0 /\ \A r \in Recs : r.type = "a" => r.val = 1
TagLet == x >= 0 /\ \E q \in {{1}, {2}} :
            LET RA == {m \in Recs : m.type = "a"}
                RB == {m \in RA : 1 \in q}
            IN  \E m \in RB : m.val = 1
OrL == x < 5 \/ (CASE x # x -> TRUE)
ImpL == x > 5 => (CASE x # x -> TRUE)
IfL == IF x < 5 THEN TRUE ELSE (CASE x # x -> TRUE)
====
