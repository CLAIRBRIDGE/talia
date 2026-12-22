------------------------------- MODULE UnsetSF -------------------------------
(* WF of the spec on Step, whose THEN path leaves y' unset: TLC's ENABLED of  *)
(* that path is TRUE with no error, so the import keeps the refusal.          *)
EXTENDS Unset
SpecF == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Step)
=============================================================================
