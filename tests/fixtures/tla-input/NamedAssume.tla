------------------------------ MODULE NamedAssume ------------------------------
(* ASSUME N == e also defines N (SimplifiedFastPaxos reads PaxosAssume).      *)
EXTENDS Naturals
CONSTANT Limit
VARIABLE x
ASSUME LimitPositive == Limit > 0
ASSUME LimitPositive /\ Limit < 10
Init == x = 0
Next == x < Limit /\ x' = x + 1
Bounded == LimitPositive => x <= Limit
================================================================================
