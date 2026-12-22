---------------------------- MODULE LetInstM ----------------------------
EXTENDS Naturals
CONSTANT Max
Bump(v, d) == IF v + d > Max THEN 0 ELSE v + d
=========================================================================
