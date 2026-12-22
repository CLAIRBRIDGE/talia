------------------------------ MODULE UnsetEn -------------------------------
(* ENABLED of an action whose path leaves y' unset: TLC's ENABLED is TRUE    *)
(* there with no error, so the import keeps refusing such a path in a model  *)
(* with ENABLED.                                                             *)
EXTENDS Unset
Alone == x' = x /\ x = 1
AloneOn == x = 1 => ENABLED Alone
=============================================================================
