---------------------------- MODULE AnnotInst ----------------------------
\* The annotation of a module instanced without a name and with the same
\* names joins the model.
EXTENDS Naturals
VARIABLE x
INSTANCE AnnotInstM
Inv == x < 3
==========================================================================
