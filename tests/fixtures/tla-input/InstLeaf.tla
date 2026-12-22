------------------------------- MODULE InstLeaf --------------------------------
(* The inner module of InstNest: instanced by InstMid.                        *)
EXTENDS Naturals
CONSTANT Limit
VARIABLE c
LInit == c = 0
LNext == c < Limit /\ c' = c + 1
================================================================================
