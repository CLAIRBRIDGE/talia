------------------------------- MODULE UnsetPF -------------------------------
(* WF inside a cfg PROPERTY: TLC computes ENABLED there, so a path that      *)
(* leaves y' unset keeps the refusal.                                         *)
EXTENDS Unset
PF == WF_<<x, y>>(Bump) => <>(y = 2)
=============================================================================
