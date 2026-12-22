------------------------------ MODULE ChooseOrder ------------------------------
(* CHOOSE over model values and over cfg strings keeps TLC's choice: TLC      *)
(* orders them by their first appearance in the cfg, not by the alphabet, so  *)
(* the first name chosen is "beta" (FirstIsBeta holds under TLC).             *)
CONSTANTS Values, Bottom, Names
VARIABLES v, w, first
Init == v = Bottom /\ w = "none" /\ first = "none"
Next == /\ v' = CHOOSE x \in Values : x # v
        /\ w' = CHOOSE n \in Names : n # w
        /\ first' = IF first = "none" THEN CHOOSE n \in Names : n # w ELSE first
FirstIsBeta == first \in {"none", "beta"}
================================================================================
